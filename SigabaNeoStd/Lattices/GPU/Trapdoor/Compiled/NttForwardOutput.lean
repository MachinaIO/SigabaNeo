import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttViews
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardControl
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttTransition
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# The output phase of `ntt_forward_kernel`

After the final block barrier thread `g` copies the four words `g`, `g + 256`,
`g + 512` and `g + 768` of the shared tile to its row of the destination view.

| instructions | content |
| --- | --- |
| 533..545 | word `g`, the five fields of the view and the address of the cell |
| 546..549 | the element width is 4, `st.u32` at 548 |
| 552..567 | the column `g + 256`, its word and its address |
| 568..571 | `st.u32` at 570 |
| 574..588 | the column `g + 512`, its word and its address |
| 589..592 | `st.u32` at 591 |
| 595..609 | the column `g + 768`, its word and its address |
| 610..613 | `st.u32` at 612 |
| 616 | `exit` |

The view is read again in front of every store, as in the listing. The 8-byte
stores at 551, 573, 594 and 615 are not reached.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-! ## Registers -/

/-- The registers that the output phase reads after the last barrier. -/
private def drainRegs (z y g : ℕ) : SymRegs :=
  [(19,viewBase z),(64,256),(68,u y),(73,0),(75,u g),(89,u (1024+4*g)),
   (91,u (1024+4*(g+256))),(92,u (1024+4*(g+512))),(93,u (1024+4*(g+768)))]

/-- In front of the store of column `i`: the taken width test `flag`, the
address `at`, the word `from` and the column of the previous load in `sum`. -/
private def cellRegs (flag «at» «from» sum : ℕ) (v : Buffer) (z y g i : ℕ) (w : UInt64) :
    SymRegs :=
  (flag,1)::(«at»,cellPtr v y (u i))::(«from»,w)::(sum,u i)::drainRegs z y g

private theorem next_column {n : ℕ} (hn : n < 1024) : low32 (u n + 256) = u (n+256) := by
  change low32 (u n + u 256) = _
  rw [← UInt64.ofNat_add,low32_ofNat (by omega)]

private theorem next_index {n : ℕ} (hn : n < 1024) :
    low32 (low32 (u n + 256)) = u (n+256) := by
  rw [next_column hn,low32_ofNat (by omega)]

private theorem first_column {g : ℕ} (hg : g < 256) :
    low32 (low32 (u g) + 256) = u (g+256) := by
  rw [low32_ofNat (by omega),next_column (by omega)]

private theorem first_index {g : ℕ} (hg : g < 256) :
    low32 (low32 (low32 (u g) + 256)) = u (g+256) := by
  rw [first_column hg,low32_ofNat (by omega)]

/-! ## One store -/

section emit

variable {T : Type} {P : Machine T} {t : T} {R W : WriteSet} {M N : Mem}
  {pc flag r b : ℕ} {σ : SymRegs} {C : List PInstr} {x v : UInt64}

/-- The taken width test, one `st.u32` through a 64-bit address and the jump
over the 8-byte store. -/
private theorem emit (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (test : C[pc]? = some (some (flag,true),.bra (pc+2)))
    (put : C[pc+2]? =
      some (none,.st .weak .generic 4 (.disp r 64 (Int.ofNat 0)) [.reg b]))
    (jump : C[pc+2+1]? = some (none,.bra (pc+6)))
    (hf : look σ flag = some 1) (hr : look σ r = some x) (hb : look σ b = some v)
    (hs : Store (P.env t) N .generic 4 x.toNat v.toNat W) :
    ∀ a : Thread, Abs a pc σ → ∃ z, Lane P t R M N a z W ∧ Abs z (pc+6) σ := by
  intro a ha
  obtain ⟨c,first,hc'⟩ := taken (R := R) (M := M) (N := N) ha hc test hf (by decide)
  have hx : src σ (.disp r 64 (Int.ofNat 0)) = some x := by
    change (look σ r).map (fun x => off x 0) = _
    rw [hr]
    rfl
  have hv : src σ (.reg b) = some v := hb
  have now : (P.env t).code[c.pc]? =
      some (none,.st .weak .generic 4 (.disp r 64 (Int.ofNat 0)) [.reg b]) := by
    rw [hc,hc'.2.1,put]
  have hd : Abs {c with pc := c.pc+1} (pc+2+1) σ :=
    ⟨hc'.1,congrArg (·+1) hc'.2.1,hc'.2.2⟩
  obtain ⟨z,last,hz⟩ := branch (R := blank) (M := M) (N := N) hd hc jump rfl
  exact ⟨z,first.before
    (leaving (Lane.store hc'.1 now (src_ok hc' hw hx) (src_ok hc' hw hv) hs) last),hz⟩

end emit

/-! ## The four stores and the exit -/

variable {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc} {b : Ports}
  {tab : Table p} {x y : ℕ → ZMod p} {M N : Mem}

/-- 533..616: thread `g` stores its four words of the tile in the destination
row and leaves the kernel. -/
theorem drain (t : Id rows count) (h : Input packed heap true t.1 b tab x)
    (m : Resident tab true t.1.val y M)
    (out : rowWords b.dst (poly t.1) N (lastValues tab true y))
    (same : ∀ l, fixedInputs b true l → (machine rows count packed heap true).init l = M l)
    (free : ∀ l, rowBytes b.dst (poly t.1) l → ¬fixedInputs b true l) :
    let P := machine rows count packed heap true
    let z := limb t.1
    let j := poly t.1
    let g := t.2.val
    ∀ a, Abs a 533 (kept g p (tailRegs true b z j g)) →
      ∃ a', Lane P t (outputReads b true t.1.val) M N a a'
        (written (outputWrites b.dst j g)) ∧
        a'.pc = (P.env t).code.length ∧ a'.fault = false := by
  intro P z j g a ha
  have hg : g < 256 := t.2.isLt
  have hc : (P.env t).code = ntt_forward_kernel.body := rfl
  have hw : (P.env t).window = 0 := (device rows count packed heap true).window t
  have arr : Tile (P.env t) t.1.val := (device rows count packed heap true).shared t
  have last : lastValues tab true y = y := funext fun _ => ite_eq_left rfl
  rw [last] at out
  have view := h.dst t
  have rowStep := read_fixed (c := t.1.val) same view.rowStep
  have pointer := read_fixed (c := t.1.val) same view.pointer
  have colStep := read_fixed (c := t.1.val) same view.colStep
  have stride := read_fixed (c := t.1.val) same view.stride
  have width := read_fixed (c := t.1.val) same view.width
  have word (i : ℕ) (hi : i < 1024) :
      Load (P.env t) (outputReads b true t.1.val) M (.sp .shared) 4 (atSlot i)
        (value y i).toNat :=
    (m.data i hi).load arr (by omega) fun l hl => Or.inr ⟨i,hi,hl⟩
  have cellStore (i : ℕ) (hi : i < 1024) :
      Store (P.env t) N .generic 4 (cellPtr b.dst j (u i)).toNat (value y i).toNat
        (b.dst.field 4 (j*1024+i)) := h.storeCell t out hi
  have ha₀ : Abs a 533 (drainRegs z j g) :=
    ha.sub (Live.sub (ρ := kept g p (tailRegs true b z j g))
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  obtain ⟨a₀,l₀,h₀⟩ := straight (P := P) (t := t) (R := outputReads b true t.1.val)
    (M := M) (N := N) ha₀ hc hw 13
    [value y g,u 4096,u b.dst.addr,u 4096,u 4,u 4]
    (cellRegs 467 465 455 75 b.dst z j g g (value y g)) rfl
    ⟨word g (by omega),rowStep,pointer,colStep,stride,width,
     rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨b₀,w₀,k₀⟩ := emit (R := outputReads b true t.1.val) (M := M) hc hw
    (pc := 546) (flag := 467) (r := 465) (b := 455) rfl rfl rfl rfl rfl rfl
    (cellStore g (by omega)) a₀ h₀
  obtain ⟨a₁,l₁,h₁⟩ := straight (P := P) (t := t) (R := outputReads b true t.1.val)
    (M := M) (N := N) k₀ hc hw 16
    [value y (g+256),u 4096,u b.dst.addr,u 4096,u 4,u 4]
    (cellRegs 484 482 470 471 b.dst z j g (g+256) (value y (g+256))) rfl
    ⟨word (g+256) (by omega),rowStep,pointer,colStep,stride,width,
     rfl,congrArg some (congrArg (cellPtr b.dst j) (first_index hg)),rfl,
     congrArg some (first_column hg),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨b₁,w₁,k₁⟩ := emit (R := outputReads b true t.1.val) (M := M) hc hw
    (pc := 568) (flag := 484) (r := 482) (b := 470) rfl rfl rfl rfl rfl rfl
    (cellStore (g+256) (by omega)) a₁ h₁
  obtain ⟨a₂,l₂,h₂⟩ := straight (P := P) (t := t) (R := outputReads b true t.1.val)
    (M := M) (N := N) k₁ hc hw 15
    [value y (g+512),u 4096,u b.dst.addr,u 4096,u 4,u 4]
    (cellRegs 500 498 486 487 b.dst z j g (g+256+256) (value y (g+512))) rfl
    ⟨word (g+512) (by omega),rowStep,pointer,colStep,stride,width,
     rfl,congrArg some (congrArg (cellPtr b.dst j) (next_index (by omega))),rfl,
     congrArg some (next_column (by omega)),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨b₂,w₂,k₂⟩ := emit (R := outputReads b true t.1.val) (M := M) hc hw
    (pc := 589) (flag := 500) (r := 498) (b := 486) rfl rfl rfl rfl rfl rfl
    (cellStore (g+512) (by omega)) a₂ h₂
  obtain ⟨a₃,l₃,h₃⟩ := straight (P := P) (t := t) (R := outputReads b true t.1.val)
    (M := M) (N := N) k₂ hc hw 15
    [value y (g+768),u 4096,u b.dst.addr,u 4096,u 4,u 4]
    (cellRegs 516 514 502 503 b.dst z j g (g+256+256+256) (value y (g+768))) rfl
    ⟨word (g+768) (by omega),rowStep,pointer,colStep,stride,width,
     rfl,congrArg some (congrArg (cellPtr b.dst j) (next_index (by omega))),rfl,
     congrArg some (next_column (by omega)),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨b₃,w₃,k₃⟩ := emit (R := outputReads b true t.1.val) (M := M) hc hw
    (pc := 610) (flag := 516) (r := 514) (b := 502) rfl rfl rfl rfl rfl rfl
    (cellStore (g+768) (by omega)) a₃ h₃
  have all : Lane P t (outputReads b true t.1.val) M N a b₃
      (written (outputWrites b.dst j g)) :=
    l₀.before (w₀.append (l₁.before (w₁.append (l₂.before (w₂.append (l₃.before
      (w₃.append (.nil b₃) fun _ hl => output_cell_free free (by omega) hl))
      fun _ hl => output_cell_free free (by omega) hl))
      fun _ hl => output_cell_free free (by omega) hl))
      fun _ hl => output_cell_free free (by omega) hl)
  exact Sum.stop all k₃ hc rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward

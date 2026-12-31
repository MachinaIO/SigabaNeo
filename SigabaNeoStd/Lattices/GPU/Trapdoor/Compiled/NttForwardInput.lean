import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardInputFourth

/-!
# The four input coefficients of one thread of `ntt_forward_kernel`

Instructions 92..293 run between the address of the first coefficient and the
loop of the passes. With `N = tile = 1024`, one block of 256 threads and 32-bit
coefficients, thread `g` takes these branches of the decoded listing.

| instructions | content |
| --- | --- |
| 92..98 | the shared addresses of `g`, `g + 256`, `g + 512`, `g + 768` |
| 99..104 | `span == size` and the width test, both taken |
| 105, 113..126 | coefficient `g` times its power, stored in the tile |
| 127..142 | the address of coefficient `g + 256` and its width test |
| 144, 168..197 | the same for `g + 256`, then the address of `g + 512` |
| 199, 222..251 | the same for `g + 512`, then the address of `g + 768` |
| 253, 277..291 | coefficient `g + 768` and the jump to 294 |

The instructions 107..112, 146..167, 201..221, 255..276 and 292..293 belong to
the paths without the first multiplication or with 64-bit coefficients. The
branches at 100, 103, 106, 142, 145, 197, 200, 251, 254 and 291 pass them by.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc} {b : Ports}
  {tab : Table p} {x : ℕ → ZMod p} {N : Mem}

omit [Fact p.Prime] in
/-- 92..104: the four shared addresses and the two taken tests. -/
private theorem approach (t : Id rows count) :
    let P := machine rows count packed heap true
    let z := limb t.1
    let y := poly t.1
    let g := t.2.val
    ∀ a, Abs a 92 ([(64,256),(68,u y),(73,0),(75,u g),(85,cellAddr b.src y g),(86,4)] ++
        header true b p z y g) →
      ∃ a', Lane P t (source b true y) P.init N a a' blank ∧
        Abs a' 105 ((85,cellAddr b.src y g)::Fill.core b p z y g) := by
  intro P z y g a ha
  have hg : g < 256 := t.2.isLt
  have hc : (P.env t).code = ntt_forward_kernel.body := rfl
  have hw : (P.env t).window = 0 := (device rows count packed heap true).window t
  have e89 : low32 (u 1024 + shl32 (u g) 2) = u (1024+4*g) := firstSlot hg
  have e91 := nextSlot (m := g+256) e89 (by omega) rfl
  have e92 := nextSlot (m := g+512) e91 (by omega) rfl
  have e93 := nextSlot (m := g+768) e92 (by omega) rfl
  obtain ⟨a1,l1,h1⟩ := straight (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    ha hc hw 8 [] ((94,1)::(86,4)::(85,cellAddr b.src y g)::Fill.core b p z y g) rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some e89,congrArg some e91,congrArg some e92,congrArg some e93,trivial⟩
  obtain ⟨a2,l2,h2⟩ := taken (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    (dest := 102) (p := 94) (v := 1) h1 hc rfl rfl (by decide)
  obtain ⟨a3,l3,h3⟩ := straight (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    h2 hc hw 1 [] ((95,1)::(85,cellAddr b.src y g)::Fill.core b p z y g) rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨a4,l4,h4⟩ := taken (P := P) (t := t) (R := source b true y) (M := P.init) (N := N)
    (dest := 105) (p := 95) (v := 1) h3 hc rfl rfl (by decide)
  exact ⟨a4,l1.before (l2.before (l3.before l4)),
    h4.sub (Live.sub (ρ := (95,1)::(85,cellAddr b.src y g)::Fill.core b p z y g)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩

/-- 92..293: a thread with the address of its first coefficient multiplies its four
coefficients by the powers of the root, stores them in the shared tile and arrives
at the loop of the passes. -/
theorem fill {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc} {b : Ports}
    {tab : Transform.Table p} {x : ℕ → ZMod p} {N : Mem} (t : Id rows count)
    (h : Input packed heap true t.1 b tab x)
    (n : Resident tab true t.1.val (firstValues tab true x) N) :
    let P := machine rows count packed heap true
    let z := limb t.1
    let y := poly t.1
    let g := t.2.val
    ∀ a, Abs a 92 ([(64,256),(68,u y),(73,0),(75,u g),(85,cellAddr b.src y g),(86,4)] ++
        header true b p z y g) →
      ∃ a', Lane P t (source b true y) P.init N a a' (written (dataWrites t.1.val g)) ∧
        Abs a' 294 (kept g p (tailRegs true b z y g)) := by
  intro P z y g a ha
  obtain ⟨a0,l0,h0⟩ := approach (N := N) t a ha
  obtain ⟨a1,l1,h1⟩ := Fill.cell0 t h n a0 h0
  obtain ⟨a2,l2,h2⟩ := Fill.cell1 t h n a1 h1
  obtain ⟨a3,l3,h3⟩ := Fill.cell2 t h n a2 h2
  obtain ⟨a4,l4,h4⟩ := Fill.cell3 t h n a3 h3
  refine ⟨a4,?_,h4⟩
  rw [← writes_eq]
  exact l0.before (l1.append (l2.append (l3.append l4 fun l hl => single_free l hl)
    fun l hl => single_free l hl) fun l hl => single_free l hl)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward

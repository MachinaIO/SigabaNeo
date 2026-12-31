import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostAccess
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResidueSites

/-!
# One row of the output loop of `gadget_kernel`

An iteration of the output loop serves four rows with the same nineteen
instructions, up to their register numbers and displacements. With the loop
pointers at row `b+3`, the site of row `b+j` runs as follows.

* It loads the digit of the row from `out->x` and reduces it modulo 2013265921.
* It stores the residue to the work buffer.
* It loads the digit again, loads the word of the row of the proposal, adds
  the two and stores the sum over the digit.

The site reads the digit twice from the memory before the row, the second
time after the store of the residue, which lies in another allocation.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Sum.DecisionFirst.FP (look_mem)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine launch Active)
variable {p : Params} {t : Id p} {s : Thread} {M N : Mem}
  {pc a j b nw no nd x : ℕ} {d : ℤ}

/-- The nineteen instructions of the site of row `b+j` at `pc`, with the digit in
register `a`. The displacements step back `3-j` rows from the loop pointers. -/
structure Code (pc a j : ℕ) : Prop where
  digit : gadget_kernel.body[pc]? = some (none,.ld .weak (.sp .global) 8 [a]
    (.disp 4528 64 (-((8192*(3-j) : ℕ) : ℤ))))
  reduce : Residue.Code gadget_kernel.body (pc+1) a
  residue : gadget_kernel.body[pc+14]? = some (none,.st .weak (.sp .global) 4
    (.disp 4527 64 (-((4096*(3-j) : ℕ) : ℤ))) [.reg (a+13)])
  again : gadget_kernel.body[pc+15]? = some (none,.ld .weak (.sp .global) 8 [a+14]
    (.disp 4528 64 (-((8192*(3-j) : ℕ) : ℤ))))
  noise : gadget_kernel.body[pc+16]? = some (none,.ld .weak (.sp .global) 8 [a+15]
    (.disp 4523 64 (-((8192*(3-j) : ℕ) : ℤ))))
  sum : gadget_kernel.body[pc+17]? = some (none,.alu (.add 64) (a+16) [.reg (a+14),.reg (a+15)])
  result : gadget_kernel.body[pc+18]? = some (none,.st .weak (.sp .global) 8
    (.disp 4528 64 (-((8192*(3-j) : ℕ) : ℤ))) [.reg (a+16)])

/-- Bytes that the site of row `i` reads: its words of `out->x` and of the proposal. -/
def reads (t : Id p) (i : ℕ) : WriteSet :=
  fun l => p.out.field 8 (Row.word t i) l ∨ p.draw.field 8 (Row.word t i) l

/-- Bytes that the site of row `i` writes: its residue and its word of `out->x`. -/
def writes (t : Id p) (i : ℕ) : WriteSet :=
  fun l => p.work.field 4 (residue t i) l ∨ p.out.field 8 (Row.word t i) l

/-- The loop pointers list only registers 4523 to 4529. -/
theorem pointers_le {r : ℕ} {v : UInt64} (h : look (pointers t b) r = some v) : r ≤ 4529 := by
  obtain ⟨c,hc,rfl⟩ := look_mem h
  simp only [pointers,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl

theorem word_back (t : Id p) (hj : j ≤ 3) :
    8*Row.word t (b+3) = 8*Row.word t (b+j)+8192*(3-j) := by
  unfold Row.word
  omega

theorem residue_back (t : Id p) (hj : j ≤ 3) :
    4*residue t (b+3) = 4*residue t (b+j)+4096*(3-j) := by
  unfold residue
  omega

/-- The site of row `b+j` on a lane that holds the loop pointers of row `b+3`. The
memory `M` before the site holds the digit `d` and the proposal word `x` of the row,
and the memory `N` after it holds the residue of the digit and the sum. The lane
keeps the loop pointers. -/
theorem site (code : Code pc a j) (ok : Residue.Runs a) (ha : 4529 < a) (hj : j ≤ 3)
    (apart_out : p.work.slot ≠ p.out.slot) (apart_draw : p.work.slot ≠ p.draw.slot)
    (act : Active t) (hb : b+j < Row.count) (admit : (launch p).Admits gadget_kernel)
    (work : p.work.Fits p.heap nw) (hw : span ≤ nw)
    (out : p.out.Fits p.heap no) (ho : Row.span ≤ no)
    (draw : p.draw.Fits p.heap nd) (hn : Row.span ≤ nd)
    (hd : -1024 ≤ d ∧ d ≤ 1024)
    (digit : p.out.initialized M 8 (Row.word t (b+j)) (ofInt 64 d))
    (noise : p.draw.initialized M 8 (Row.word t (b+j)) x)
    (res : p.work.initialized N 4 (residue t (b+j)) (d % 2013265921).toNat)
    (sum : p.out.initialized N 8 (Row.word t (b+j)) ((ofInt 64 d+x) % 2^64))
    (hs : Abs s pc (pointers t b)) :
    ∃ z, Lane (machine p) t (reads t (b+j)) M N s z (writes t (b+j)) ∧
      Abs z (pc+19) (pointers t b) := by
  have dlt : ofInt 64 d < 2^64 := digit.1
  have xlt : x < 2^64 := noise.1
  have rlt : (d % 2013265921).toNat < 2^64 := by omega
  have wo : 8*Row.word t (b+j)+8 ≤ no := Row.word_fits act hb ho
  have wd : 8*Row.word t (b+j)+8 ≤ nd := Row.word_fits act hb hn
  have back : 8192*(3-j) < 2^64 := by omega
  have outPtr : ∀ {ρ : SymRegs}, look ρ 4528 = look (pointers t b) 4528 →
      src ρ (.disp 4528 64 (-((8192*(3-j) : ℕ) : ℤ))) =
        some (addPtr p.out.addr (8*Row.word t (b+j))) := by
    intro ρ h
    have e : look ρ 4528 = some (addPtr p.out.addr (8*Row.word t (b+3))) := h
    rw [src_back e back,word_back t hj,rewind]
  -- Instruction `pc`: the digit.
  obtain ⟨s₁,l₁,h₁⟩ := load (t := t) (R := reads t (b+j)) (M := M) (N := N) code.digit
    (outPtr rfl) dlt (read out admit (.inr rfl) wo t (fun _ h => .inl h) digit) hs
  -- Instructions `pc+1` to `pc+13`: its residue.
  obtain ⟨s₂,l₂,h₂⟩ := Residue.abs (P := machine p) (t := t) (R := reads t (b+j)) (M := M)
    (N := N) ok (Entry.code t) code.reduce.read hd
    (by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact .inl (Nat.le_refl _)
      · simp only [pointers,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact .inl (by omega))
    look_head h₁
  rw [show pc+1+13 = pc+14 by omega] at h₂
  -- Instruction `pc+14`: the store of the residue.
  obtain ⟨s₃,l₃,h₃⟩ := store (t := t) (R := reads t (b+j)) (M := M) (N := N) code.residue
    (x := addPtr p.work.addr (4*residue t (b+j)))
    (by
      have e : look ((a+13,u (d % 2013265921).toNat)::(a,u (ofInt 64 d))::pointers t b) 4527 =
          some (addPtr p.work.addr (4*residue t (b+3))) :=
        (look_tail (by omega)).trans (look_tail (by omega))
      rw [src_back e (by omega),residue_back t hj,rewind])
    look_head rlt (write work admit (.inl rfl) (fits act hb hw) t res) h₂
  rw [show pc+14+1 = pc+15 by omega] at h₃
  -- Instruction `pc+15`: the digit again, from the memory before the site.
  obtain ⟨s₄,l₄,h₄⟩ := load (t := t) (R := reads t (b+j)) (M := M) (N := N) code.again
    (outPtr ((look_tail (by omega)).trans (look_tail (by omega)))) dlt
    (read out admit (.inr rfl) wo t (fun _ h => .inl h) digit) h₃
  rw [show pc+15+1 = pc+16 by omega] at h₄
  -- Instruction `pc+16`: the word of the proposal.
  obtain ⟨s₅,l₅,h₅⟩ := load (t := t) (R := reads t (b+j)) (M := M) (N := N) code.noise
    (x := addPtr p.draw.addr (8*Row.word t (b+j)))
    (by
      have e : look ((a+14,u (ofInt 64 d))::(a+13,u (d % 2013265921).toNat)::
          (a,u (ofInt 64 d))::pointers t b) 4523 =
          some (addPtr p.draw.addr (8*Row.word t (b+3))) :=
        (look_tail (by omega)).trans ((look_tail (by omega)).trans (look_tail (by omega)))
      rw [src_back e back,word_back t hj,rewind])
    xlt (read draw admit (.inr rfl) wd t (fun _ h => .inr h) noise) h₄
  rw [show pc+16+1 = pc+17 by omega] at h₅
  -- Instruction `pc+17`: the sum.
  obtain ⟨s₆,l₆,h₆⟩ := Entry.alu (t := t) (R := reads t (b+j)) (M := M) (N := N)
    (w := u ((ofInt 64 d+x) % 2^64)) code.sum
    (DigitStore.regReg ((look_tail (by omega)).trans look_head) look_head)
    (congrArg some (sum_word dlt xlt)) h₅
  rw [show pc+17+1 = pc+18 by omega] at h₆
  -- Instruction `pc+18`: the store of the sum over the digit.
  obtain ⟨z,l₇,hz⟩ := store (t := t) (R := blank) (M := M) (N := N) code.result
    (outPtr ((look_tail (by omega)).trans ((look_tail (by omega)).trans
      ((look_tail (by omega)).trans ((look_tail (by omega)).trans (look_tail (by omega)))))))
    look_head (Nat.mod_lt _ (by decide)) (write out admit (.inr rfl) wo t sum) h₆
  rw [show pc+18+1 = pc+19 by omega] at hz
  have free : ∀ l, p.work.field 4 (residue t (b+j)) l → ¬reads t (b+j) l := by
    intro l hl hr
    rcases hr with hr | hr
    · exact Buffer.apart hr (Buffer.disjoint apart_out hl)
    · exact Buffer.apart hr (Buffer.disjoint apart_draw hl)
  refine ⟨z,l₁.before (l₂.before
    (l₃.append ((l₄.before (l₅.before l₆)).publish l₇) free)),hz.sub ?_⟩
  intro r v k
  have le := pointers_le k
  rw [look_tail (by omega),look_tail (by omega),look_tail (by omega),look_tail (by omega),
    look_tail (by omega)]
  exact k

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post

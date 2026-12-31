import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostRow
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostControl

/-!
# The output loop of the binary gadget sampler

The output loop of `gadget_kernel` is entered at instruction 5115 with row
counter 0 and left at instruction 5175 with row counter 28.

* A pass with row counter `b` serves rows `b`, `b+1` and `b+2`, then tests the counter.
* Below 28 it serves row `b+3` and moves the counter and the pointers four rows on.
* At 28 it leaves. Seven full passes and the last three rows cover all 31 rows.

Every row reads its word of `out->x` and of the proposal from the memory
before the loop. No row writes a byte that a later row reads.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine launch Active)
variable {p : Params} {t : Id p} {s a : Thread} {M N : Mem} {W : WriteSet} {j b k m : ℕ}

/-- Bytes that the loop reads: the words of `out->x` and of the proposal of all rows. -/
def source (t : Id p) : WriteSet := fun l => ∃ i < Row.count, reads t i l

/-- Bytes that the loop writes: the residues and the words of `out->x` of all rows. -/
def both (t : Id p) : WriteSet := fun l => ∃ i < Row.count, writes t i l

/-- The buffers of a lane and the contents of its rows before and after the loop.
Row `i` holds the digit `d` and the proposal word `x` before, and the residue
of `d` and the sum of both words after. -/
structure Data (t : Id p) (M N : Mem) : Prop where
  apart_out : p.work.slot ≠ p.out.slot
  apart_draw : p.work.slot ≠ p.draw.slot
  apart : p.out.slot ≠ p.draw.slot
  act : Active t
  admit : (launch p).Admits gadget_kernel
  work : p.work.Fits p.heap span
  out : p.out.Fits p.heap Row.span
  draw : p.draw.Fits p.heap Row.span
  rows : ∀ i < Row.count, ∃ (d : ℤ) (x : ℕ), -1024 ≤ d ∧ d ≤ 1024 ∧
    p.out.initialized M 8 (Row.word t i) (ofInt 64 d) ∧
    p.draw.initialized M 8 (Row.word t i) x ∧
    p.work.initialized N 4 (residue t i) (d % 2013265921).toNat ∧
    p.out.initialized N 8 (Row.word t i) ((ofInt 64 d+x) % 2^64)

/-- Bytes that the rows below `k` write. -/
private def done (t : Id p) (k : ℕ) : WriteSet := fun l => ∃ i < k, writes t i l

private theorem done_zero : (blank : WriteSet) = done t 0 :=
  funext fun _ => propext ⟨False.elim,fun ⟨_,h,_⟩ => absurd h (Nat.not_lt_zero _)⟩

private theorem done_succ : (fun l => done t k l ∨ writes t k l) = done t (k+1) := by
  funext l
  refine propext ⟨?_,?_⟩
  · rintro (⟨i,hi,h⟩ | h)
    · exact ⟨i,by omega,h⟩
    · exact ⟨k,by omega,h⟩
  · rintro ⟨i,hi,h⟩
    by_cases e : i = k
    · subst e
      exact .inr h
    · exact .inl ⟨i,by omega,h⟩

/-- A row reads no byte that an earlier row has written. -/
private theorem free (h : Data t M N) (l : Loc) (hw : done t k l) : ¬reads t k l := by
  obtain ⟨i,hi,hw⟩ := hw
  intro hr
  rcases hw with hw | hw <;> rcases hr with hr | hr
  · exact Buffer.apart hr (Buffer.disjoint h.apart_out hw)
  · exact Buffer.apart hr (Buffer.disjoint h.apart_draw hw)
  · have e := (Row.word_unique h.act h.act hw hr).2
    omega
  · exact Buffer.apart hr (Buffer.disjoint h.apart hw)

/-- A segment that touches no memory extends a lane of the loop. -/
private theorem idle (pre : Lane (machine p) t (source t) M N s a W) {z : Thread}
    (step : Lane (machine p) t blank M N a z blank) :
    Lane (machine p) t (source t) M N s z W := by
  have e : (fun l => W l ∨ blank l) = W := funext fun _ => propext (or_iff_left id)
  exact e ▸ pre.follow step (fun _ h => h.elim) (fun _ _ h => h)

/-- The site of row `k = b+j` extends a lane that has served the rows below `k`. -/
private theorem next (h : Data t M N) (hj : j < 4) (hk : k = b+j) (lt : k < Row.count)
    (pre : Lane (machine p) t (source t) M N s a (done t k))
    (ha : Abs a (start j) (pointers t b)) :
    ∃ z, Lane (machine p) t (source t) M N s z (done t (k+1)) ∧
      Abs z (start j+19) (pointers t b) := by
  subst hk
  obtain ⟨d,x,lo,hi,digit,noise,res,sum⟩ := h.rows (b+j) lt
  obtain ⟨z,l,hz⟩ := row (s := a) hj h.apart_out h.apart_draw h.act lt h.admit
    h.work (Nat.le_refl _) h.out (Nat.le_refl _) h.draw (Nat.le_refl _) ⟨lo,hi⟩
    digit noise res sum ha
  exact ⟨z,done_succ ▸ pre.follow l (fun _ hl => ⟨b+j,lt,hl⟩) (free h),hz⟩

/-- The first three rows of a pass and the test of the row counter. -/
private theorem three (h : Data t M N) (hb : b ≤ 28)
    (pre : Lane (machine p) t (source t) M N s a (done t b))
    (ha : Abs a 5115 (pointers t b)) :
    ∃ z, Lane (machine p) t (source t) M N s z (done t (b+3)) ∧
      Abs z (if b = 28 then 5175 else 5092) (pointers t b) := by
  have lt : b+2 < Row.count := by unfold Row.count; omega
  obtain ⟨a₁,l₁,h₁⟩ := next (j := 0) (k := b) h (by decide) rfl (by omega) pre ha
  obtain ⟨a₂,l₂,h₂⟩ := next (j := 1) (k := b+1) h (by decide) rfl (by omega) l₁ h₁
  obtain ⟨a₃,l₃,h₃⟩ := next (j := 2) (k := b+2) h (by decide) rfl lt l₂ h₂
  obtain ⟨z,l₄,hz⟩ := test (t := t) (R := blank) (M := M) (N := N) hb h₃
  exact ⟨z,idle l₃ l₄,hz⟩

/-- A pass that continues: four rows and the advance of the pointers. -/
private theorem pass (h : Data t M N) (hb : b < 28)
    (pre : Lane (machine p) t (source t) M N s a (done t b))
    (ha : Abs a 5115 (pointers t b)) :
    ∃ z, Lane (machine p) t (source t) M N s z (done t (b+4)) ∧
      Abs z 5115 (pointers t (b+4)) := by
  obtain ⟨a₁,l₁,h₁⟩ := three h (by omega) pre ha
  rw [ite_eq_right (by omega)] at h₁
  obtain ⟨a₂,l₂,h₂⟩ := next (j := 3) (k := b+3) h (by decide) rfl
    (by unfold Row.count; omega) l₁ h₁
  obtain ⟨z,l₃,hz⟩ := advance (t := t) (R := blank) (M := M) (N := N) hb h₂
  exact ⟨z,idle l₂ l₃,hz⟩

/-- The first `m` passes serve the rows below `4*m`. -/
private theorem passes (h : Data t M N) (hs : Abs s 5115 (pointers t 0)) (hm : m ≤ 7) :
    ∃ z, Lane (machine p) t (source t) M N s z (done t (4*m)) ∧
      Abs z 5115 (pointers t (4*m)) := by
  induction m with
  | zero => exact ⟨s,done_zero ▸ Lane.nil s,hs⟩
  | succ n ih =>
    obtain ⟨a,l,ha⟩ := ih (by omega)
    have lt : 4*n < 28 := by omega
    exact pass h lt l ha

/-- The output loop: from instruction 5115 with row counter 0 to instruction 5175
with row counter 28. It reads the digits and the proposal words of all 31 rows
and writes their residues and sums. -/
theorem loop (h : Data t M N) (hs : Abs s 5115 (pointers t 0)) :
    ∃ z, Lane (machine p) t (source t) M N s z (both t) ∧ Abs z 5175 (pointers t 28) := by
  obtain ⟨a,l,ha⟩ := passes (m := 7) h hs (Nat.le_refl _)
  obtain ⟨z,l',hz⟩ := three (b := 28) h (Nat.le_refl _) l ha
  exact ⟨z,l',hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post

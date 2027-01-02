import SigabaNeoStd.Lattices.GPU.Runtime.GaussianBudget

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

theorem fraction_ok (_h : Valid v) (i : ℕ) (ok : c.Valid v.words) (a f : ℕ) (flag : Bool) :
    let z := v.fraction i a c flag f
    z.cur.Valid v.words ∧ v.budget z.cur ≤ v.budget c ∧ z.value < 2 ∧
      (z.value ≠ 0 → z.ok = true → v.budget z.cur < v.budget c) := by
  induction f generalizing c a flag with
  | zero => exact ⟨ok,le_rfl,Nat.zero_lt_succ _,fun e => (e rfl).elim⟩
  | succ f ih =>
    rw [Input.fraction];split
    · exact ⟨ok,le_rfl,Nat.zero_lt_succ _,fun e => (e rfl).elim⟩
    have u := read_spent v i ok (by decide : 0 < 1) (by decide)
    dsimp only
    split
    · obtain ⟨b,d,l,t⟩ := ih u.valid (if decide (v.denom ≤ 2*a) then 2*a-v.denom else 2*a)
        (v.read i c 1).ok
      exact ⟨b,d.trans u.le,l,fun x y => (t x y).trans_le u.le⟩
    · have bit : (decide (v.denom ≤ 2*a)).toNat < 2 := by
        cases decide (v.denom ≤ 2*a) <;> decide
      exact ⟨u.valid,u.le,bit,fun _ => u.strict⟩

theorem expFrom_ok (h : Valid v) (i : ℕ) (ok : c.Valid v.words) (pos : 0 < n)
    (l : n+v.budget c < B) (a f : ℕ) :
    (v.expFrom i a n c f).cur.Valid v.words := by
  induction f generalizing c n with
  | zero => exact ok
  | succ f ih =>
    have b : (v.below i n c).cur.Valid v.words ∧ v.budget (v.below i n c).cur ≤ v.budget c := by
      by_cases z : n = 1
      · rw [Input.below,ite_eq_left z];exact ⟨ok,le_rfl⟩
      have u := (below_ok i ok (by omega : 2 ≤ n) (by omega)).1
      exact ⟨u.valid,u.le⟩
    rw [Input.expFrom];split
    · exact b.1
    obtain ⟨valid,_,_,strict⟩ := fraction_ok h i b.1 a (v.budget (v.below i n c).cur+2)
      (v.below i n c).ok
    dsimp only
    split
    · exact valid
    · rename_i nz
      split
      · rename_i alive
        have := (strict nz alive).trans_le b.2
        exact ih valid (by omega : 0 < n+1) (by omega)
      · exact valid

theorem units_ok (h : Valid v) (i : ℕ) (ok : c.Valid v.words) (n : ℕ) :
    (v.units i c n).cur.Valid v.words := by
  induction n generalizing c with
  | zero => exact ok
  | succ n ih =>
    have b := (unit_ok h i ok).1.valid
    rw [Input.units];split
    · exact b
    · exact ih b

theorem accept_ok (h : Valid v) (i x k : ℕ) (ok : c.Valid v.words) :
    (v.accept i x k c).cur.Valid v.words := by
  let cap := v.budget c+k
  let q := v.ratio x cap
  have b := units_ok h i ok (min q.whole (cap+1)+1-k)
  rw [Input.accept];split
  · exact b
  · exact expFrom_ok h i b (by decide : 0 < 1) (by have := h.budget b;omega) _ _

theorem attempt_ok (h : Valid v) (i : ℕ) (ok : c.Valid v.words)
    (b : (v.attempt i c).value ≠ 0) : v.proposed i c < B := by
  apply proposed_lt h i ok
  by_contra! e
  exact b (by rw [Input.attempt,ite_eq_left e])

theorem attempt_valid (h : Valid v) (i : ℕ) (ok : c.Valid v.words) :
    (v.attempt i c).cur.Valid v.words := by
  have u := (length_ok h i ok).1
  rw [Input.attempt];split
  · exact u
  · rename_i e
    have x := (magnitude_ok h i u (Nat.le_of_not_gt e)).1
    have z := (read_ok v i x (by decide : 1 ≤ 64)).1
    rw [Input.candidate];split
    · exact z
    · exact accept_ok h i _ _ z

theorem word_lt (h : Valid v) (i : ℕ) : v.word i < B := by
  suffices ∀ n (c : Cursor), c.Valid v.words → (v.loop i c n).getD 0 < B from this _ _ (Cursor.start _)
  intro n
  induction n with
  | zero => intro c _;simp [Input.loop]
  | succ n ih =>
    intro c ok
    have a := attempt_valid h i ok
    rw [Input.loop];split
    · simp
    split
    · exact ih _ a
    · exact attempt_ok h i ok ‹_›

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample

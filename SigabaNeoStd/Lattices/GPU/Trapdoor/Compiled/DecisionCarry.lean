import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionDiscard

/-! # Rounding up an unbounded quotient with an eight-word result -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 32768
set_option maxHeartbeats 4700000


namespace Round

set_option exponentiation.threshold 512

variable {q i j : ℕ}

theorem succ_div_full {b : ℕ} (h : (q+1) % b = 0) : (q+1) / b = q / b + 1 := by
  rw [Nat.succ_div,ite_eq_left (Nat.dvd_of_mod_eq_zero h)]

theorem succ_div_stop {b : ℕ} (h : ¬(q+1) % b = 0) : (q+1) / b = q / b := by
  rw [Nat.succ_div,ite_eq_right (fun k => h (Nat.mod_eq_zero_of_dvd k)),Nat.add_zero]

/-- Every word below word `i` is full exactly when adding one clears the low `32 i` bits. -/
theorem full_iff (q i : ℕ) :
    (∀ j < i, Fixed.word q j = 2^32-1) ↔ (q+1) % 2^(32*i) = 0 := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have split : (∀ j < i+1, Fixed.word q j = 2^32-1) ↔
        (∀ j < i, Fixed.word q j = 2^32-1) ∧ Fixed.word q i = 2^32-1 :=
      ⟨fun h => ⟨fun j hj => h j (by omega),h i (by omega)⟩,fun h j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with k | rfl
        · exact h.1 j k
        · exact h.2⟩
    have pos : 0 < 2^(32*i) := by positivity
    rw [split,ih,show 32*(i+1) = 32*i+32 by ring,pow_add,Nat.mod_mul]
    unfold Fixed.word
    generalize 2^(32*i) = b at *
    by_cases z : (q+1) % b = 0
    · rw [z,succ_div_full z]
      simp only [Nat.zero_add,true_and,Nat.mul_eq_zero]
      constructor
      · intro k
        right
        omega
      · rintro (k | k) <;> omega
    · exact ⟨fun h => absurd h.1 z,fun h => absurd (Nat.add_eq_zero_iff.mp h).1 z⟩

/-- Word `i` of the successor when every lower word is full. -/
theorem word_succ_full (h : ∀ j < i, Fixed.word q j = 2^32-1) :
    Fixed.word (q+1) i = (Fixed.word q i + 1) % 2^32 := by
  unfold Fixed.word
  rw [succ_div_full ((full_iff q i).mp h)]
  omega

/-- Word `i` of the successor when a lower word absorbs the carry. -/
theorem word_succ_stop (hj : j < i) (h : Fixed.word q j ≠ 2^32-1) :
    Fixed.word (q+1) i = Fixed.word q i := by
  unfold Fixed.word
  rw [succ_div_stop fun k => h ((full_iff q i).mpr k j hj)]


def Full (q i : ℕ) := ∀ j < i, Fixed.word q j = 2^32-1
def more (q i : ℕ) := taken (Discard.nz ((Fixed.word q i+1)%2^32))
def last (q : ℕ) :=
  (choose 1 0 (bit (Cmp.eq.on 32 true ((Fixed.word q 6+1)%2^32) 0))+Fixed.word q 7)%2^32

theorem Full.step (h : Full q i) (hi : Fixed.word q i = 2^32-1) : Full q (i+1) := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with a|rfl
  · exact h _ a
  · exact hi

theorem test (q i : ℕ) : more q i = decide (Fixed.word q i ≠ 2^32-1) := by
  have := Fixed.word_lt q i
  rw [more,Discard.nz_eq (by omega),taken_bit]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,decide_eq_true_iff]
  omega

theorem send (h : Fixed.word q i = 2^32-1) : more q i = false :=
  (test q i).trans (decide_eq_false (not_not.mpr h))

theorem stop (h : Fixed.word q i ≠ 2^32-1) : more q i = true :=
  (test q i).trans (decide_eq_true h)

theorem cleared (h : Full q i) (hi : Fixed.word q i = 2^32-1) :
    0 = Fixed.word (q+1) i := by rw [word_succ_full h,hi];rfl

theorem last_eq (h : Full q 6) : last q = Fixed.word (q+1) 7 := by
  have := Fixed.word_lt q 6
  have z : Cmp.eq.on 32 true ((Fixed.word q 6+1)%2^32) 0 = true ↔
      Fixed.word q 6 = 2^32-1 :=
    (signed32 (by omega) (by decide)).trans (by omega)
  rw [last,choose_eq]
  by_cases hi : Fixed.word q 6 = 2^32-1
  · rw [ite_eq_left (z.mpr hi),word_succ_full (h.step hi),Nat.add_comm]
  · rw [ite_eq_right (mt z.mp hi),word_succ_stop (by decide : 6 < 7) hi,Nat.zero_add,
      Nat.mod_eq_of_lt (Fixed.word_lt _ _)]

def ceil (y b : ℕ) := y/2^b + if y%2^b = 0 then 0 else 1

end Round

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

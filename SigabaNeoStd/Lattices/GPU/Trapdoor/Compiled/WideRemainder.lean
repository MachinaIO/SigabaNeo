import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideDivision

/-!
# Remainder words of the compiler-emitted 128-bit division

After the quotient estimate of `WideDivision`, the compiled code keeps the two low 32-bit
words of `x - q * d` together with the borrow of that subtraction, and adds the divisor back
once for every correction step. The quotient digit and its remainder are then reused by the
next step of the long division.

This file states those words over `Nat` and proves that

* the word-by-word subtraction with borrow computes them,
* one add-back with carry moves them from the estimate `q` to `q - 1`, and
* at the exact quotient they hold the remainder `x % d`.

Everything is pure arithmetic and independent of the PTX model.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision

/-- The low word of the wrapped difference `x - q * d`. -/
def lo (x d q : Nat) : Nat :=
  (x + 2 ^ 64 - q * d) % 2 ^ 32

/-- The high word of the wrapped difference `x - q * d`. -/
def hi (x d q : Nat) : Nat :=
  (x + 2 ^ 64 - q * d) / 2 ^ 32 % 2 ^ 32

/-- The flag of the subtraction `x - q * d`: zero exactly when it borrows. -/
def flag (x d q : Nat) : Nat :=
  if x < q * d then 0 else 1

/-- The product of two 32-bit words is a 64-bit value. -/
theorem mul_lt (hq : q < 2 ^ 32) (hd : d < 2 ^ 32) : q * d < 2 ^ 64 := by
  have h := Nat.mul_le_mul (show q ≤ 2 ^ 32 - 1 by omega) (show d ≤ 2 ^ 32 - 1 by omega)
  omega

/-- The two-word subtraction with borrow computes the difference words and the flag. -/
theorem sub_words (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hq : q < 2 ^ 32) (hd : d < 2 ^ 32) :
    lo (a * 2 ^ 32 + b) d q = (b + 2 ^ 32 - q * d % 2 ^ 32) % 2 ^ 32 ∧
    hi (a * 2 ^ 32 + b) d q =
      (a + 2 ^ 32 - (q * d / 2 ^ 32 + (if b < q * d % 2 ^ 32 then 1 else 0))) % 2 ^ 32 ∧
    flag (a * 2 ^ 32 + b) d q =
      (if q * d / 2 ^ 32 + (if b < q * d % 2 ^ 32 then 1 else 0) ≤ a then 1 else 0) := by
  have hp := mul_lt hq hd
  simp only [lo, hi, flag]
  generalize q * d = p at hp ⊢
  by_cases h1 : b < p % 2 ^ 32 <;> simp only [h1, ↓reduceIte] <;>
    refine ⟨by omega, by omega, ?_⟩ <;> split <;> split <;> omega

/-- One add-back with carry moves the difference words and the flag from `q` to `q - 1`. -/
theorem add_back (hx : x < 2 ^ 64) (hd : d < 2 ^ 32) (hq : q < 2 ^ 32) (h : x < q * d) :
    (lo x d q + d) % 2 ^ 32 = lo x d (q - 1) ∧
    (hi x d q + (if 2 ^ 32 ≤ lo x d q + d then 1 else 0)) % 2 ^ 32 = hi x d (q - 1) ∧
    (if 2 ^ 32 ≤ hi x d q + (if 2 ^ 32 ≤ lo x d q + d then 1 else 0) then 1 else 0) =
      flag x d (q - 1) := by
  have hp := mul_lt hq hd
  have hq1 : (q - 1) * d = q * d - d := Nat.sub_one_mul q d
  have hle : d ≤ q * d := Nat.le_mul_of_pos_left d (by
    rcases Nat.eq_zero_or_pos q with rfl | h0
    · simp at h
    · exact h0)
  simp only [lo, hi, flag, hq1]
  have key : ∀ p : Nat, p < 2 ^ 64 → d ≤ p → x < p →
      ((x + 2 ^ 64 - p) % 2 ^ 32 + d) % 2 ^ 32 = (x + 2 ^ 64 - (p - d)) % 2 ^ 32 ∧
      ((x + 2 ^ 64 - p) / 2 ^ 32 % 2 ^ 32 +
          (if 2 ^ 32 ≤ (x + 2 ^ 64 - p) % 2 ^ 32 + d then 1 else 0)) % 2 ^ 32 =
        (x + 2 ^ 64 - (p - d)) / 2 ^ 32 % 2 ^ 32 ∧
      (if 2 ^ 32 ≤ (x + 2 ^ 64 - p) / 2 ^ 32 % 2 ^ 32 +
          (if 2 ^ 32 ≤ (x + 2 ^ 64 - p) % 2 ^ 32 + d then 1 else 0) then 1 else 0) =
        (if x < p - d then 0 else 1) := by
    intro p hp hle h
    by_cases h1 : 2 ^ 32 ≤ (x + 2 ^ 64 - p) % 2 ^ 32 + d <;> simp only [h1, ↓reduceIte] <;>
      refine ⟨by omega, by omega, ?_⟩ <;> split <;> split <;> omega
  exact key _ hp hle h

/-- At the exact quotient the difference words hold the remainder. -/
theorem exact (h0 : 0 < d) (hd : d < 2 ^ 32) :
    lo x d (x / d) = x % d ∧ hi x d (x / d) = 0 := by
  have hm := Nat.div_add_mod' x d
  have hr := Nat.mod_lt x h0
  simp only [lo, hi]
  generalize x / d * d = p at hm ⊢
  generalize x % d = r at hm hr ⊢
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision

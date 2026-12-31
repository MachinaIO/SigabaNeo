/-!
# Compiler-emitted 128-bit division by a doubled modulus

The NTT table preparation and the matrix multiplication of the fixed CUDA transform divide
a 128-bit value by a 64-bit modulus. The compiler lowers each such division to a schoolbook
long division in base `B = 2^32` by the normalised divisor `d`, twice the modulus. One step
divides the two-digit value `a * B + b`, whose high digit satisfies `a < d`, as follows.

* It forms a quotient estimate from a fixed seed `k`, close to `B * (B - d) / d`, with one
  wrapping multiplication, two wrapping additions and one comparison of `b` with `d`.
* It saturates the estimate at `B - 1` when the wrapping addition overflows.
* It decrements the estimate at most twice while it exceeds the dividend.

This file states that step over `Nat` and proves that it returns the exact quotient for the
two divisors of `mp12.cuh`. Everything is pure arithmetic and independent of the PTX model.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision

/-- The two normalised divisors, twice the moduli of `mp12.cuh`, with their seeds. -/
def valid (d k : Nat) : Prop :=
  (d = 4026531842 ∧ k = 286331151) ∨ (d = 3623878658 ∧ k = 795364312)

/-- The saturated quotient estimate of the two-digit value `a * 2^32 + b`. -/
def guess (d k a b : Nat) : Nat :=
  min (2 ^ 32 - 1) (a * k / 2 ^ 32 + (a + 2 - (if b < d then 1 else 0)))

/-- One correction step: decrement an estimate that exceeds the dividend. -/
def adjust (x d q : Nat) : Nat :=
  if x < q * d then q - 1 else q

/-- A valid divisor is a 32-bit word. -/
theorem valid_lt (h : valid d k) : d < 2 ^ 32 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The estimate never undershoots the quotient and overshoots it by at most two. -/
theorem bounds (h : valid d k) (ha : a < d) (hb : b < 2 ^ 32) :
    (a * 2 ^ 32 + b) / d ≤ guess d k a b ∧ guess d k a b ≤ (a * 2 ^ 32 + b) / d + 2 := by
  unfold guess
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hc : b < 4026531842
    · simp only [hc, ↓reduceIte]; omega
    · simp only [hc, ↓reduceIte]; omega
  · by_cases hc : b < 3623878658
    · simp only [hc, ↓reduceIte]; omega
    · simp only [hc, ↓reduceIte]; omega

/-- A wrapping sum that overflows is smaller than its addend, and then saturates. -/
theorem wrap_saturate (hs : a < s) (hsa : s ≤ a + 2) (hsB : s < 2 ^ 32)
    (ht : t + 2 < 2 ^ 32) :
    (if (t + s % 2 ^ 32) % 2 ^ 32 < a then 2 ^ 32 - 1 else (t + s % 2 ^ 32) % 2 ^ 32) =
      min (2 ^ 32 - 1) (t + s) := by
  rw [Nat.mod_eq_of_lt hsB]
  by_cases h : t + s < 2 ^ 32
  · rw [Nat.mod_eq_of_lt h]
    have hna : ¬ t + s < a := by omega
    simp only [hna, ↓reduceIte]
    omega
  · have hw : (t + s) % 2 ^ 32 = t + s - 2 ^ 32 := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hw]
    have hlt : t + s - 2 ^ 32 < a := by omega
    simp only [hlt, ↓reduceIte]
    omega

/-- The wrapping 32-bit computation with its overflow test returns the saturated estimate. -/
theorem capped (h : valid d k) (ha : a < d) (_hb : b < 2 ^ 32) :
    let u := (a * k / 2 ^ 32 + ((a + 2 - (if b < d then 1 else 0)) % 2 ^ 32)) % 2 ^ 32
    (if u < a then 2 ^ 32 - 1 else u) = guess d k a b := by
  intro u
  have hs : a < a + 2 - (if b < d then 1 else 0) := by
    by_cases hc : b < d <;> simp only [hc, ↓reduceIte] <;> omega
  have hsa : a + 2 - (if b < d then 1 else 0) ≤ a + 2 := Nat.sub_le _ _
  have hsB : a + 2 - (if b < d then 1 else 0) < 2 ^ 32 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have ht : a * k / 2 ^ 32 + 2 < 2 ^ 32 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  exact wrap_saturate hs hsa hsB ht

/-- Two corrections turn any estimate within two of the quotient into the quotient. -/
theorem adjust_adjust (hd : 0 < d) (hlo : x / d ≤ g) (hhi : g ≤ x / d + 2) :
    adjust x d (adjust x d g) = x / d := by
  have step : ∀ q, x / d ≤ q → adjust x d q = if q = x / d then q else q - 1 := by
    intro q hq
    unfold adjust
    by_cases he : q = x / d
    · have hn : ¬ x < q * d := by
        rw [he]
        exact Nat.not_lt.mpr (Nat.div_mul_le_self x d)
      subst he
      simp only [hn, ↓reduceIte]
    · have hlt : x / d < q := Nat.lt_of_le_of_ne hq (Ne.symm he)
      have hx : x < q * d := (Nat.div_lt_iff_lt_mul hd).mp hlt
      simp only [he, hx, ↓reduceIte]
  rw [step g hlo]
  by_cases h0 : g = x / d
  · simp only [h0, ↓reduceIte]
    rw [step (x / d) (Nat.le_refl _)]
    simp only [↓reduceIte]
  · simp only [h0, ↓reduceIte]
    have h1 : x / d ≤ g - 1 :=
      Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne hlo (Ne.symm h0))
    rw [step (g - 1) h1]
    by_cases h2 : g - 1 = x / d
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      generalize x / d = m at hlo hhi h0 h1 h2 ⊢
      omega

/-- The saturated estimate followed by two corrections is the exact quotient. -/
theorem corrected (h : valid d k) (ha : a < d) (hb : b < 2 ^ 32) :
    let x := a * 2 ^ 32 + b
    let g := guess d k a b
    adjust x d (adjust x d g) = x / d := by
  intro x g
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  exact adjust_adjust hd (bounds h ha hb).1 (bounds h ha hb).2

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision

import SigabaNeoStd.Lattices.Trapdoor.MP12.Scalar
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Eliminating the unknown normalizers

If two laws have the same unnormalized mass up to pointwise factors, sum one
inequality before applying the other. This incurs two factors per draw.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

variable {ℓ : ℕ}

open Cslib.Probability

def preError (ℓ k : ℕ) : ℝ := 4 * k * ε ℓ

theorem preError_nonneg (ℓ k : ℕ) : 0 ≤ preError ℓ k := by
  unfold preError
  have := (ε_pos ℓ)
  positivity

theorem relative_error (ℓ k : ℕ) :
    ENNReal.ofReal (1-preError ℓ k) * upper ℓ ^(k+k) ≤ lower ℓ ^(k+k) := by
  have he := (ε_pos ℓ)
  have hs := (ε_small ℓ)
  have h : 1 - preError ℓ k ≤ (1 - 2*ε ℓ)^(k+k) := by
    have hl := one_add_mul_le_pow (by linarith : -2 ≤ -(2*ε ℓ)) (k+k)
    rw [sub_eq_add_neg]
    push_cast at hl
    exact le_trans (by unfold preError; linarith) hl
  calc
    _ ≤ ENNReal.ofReal ((1-2*ε ℓ)^(k+k)) * upper ℓ ^(k+k) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl
    _ ≤ _ := by
      unfold lower upper
      rw [← ENNReal.ofReal_pow (by linarith : 0 ≤ 1+ε ℓ),
        ← ENNReal.ofReal_mul (pow_nonneg (by linarith : 0 ≤ 1-2*ε ℓ) _), ← mul_pow,
        ← ENNReal.ofReal_pow (by linarith : 0 ≤ 1-ε ℓ)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (by linarith)
        (by linarith)) (by nlinarith) _)

variable {α : Type} {k : ℕ} {a b : ℝ≥0∞} {p q : PMF α} {weight : α → ℝ≥0∞}

theorem compare_bands (hb : 0 < b) (ht : b < ⊤)
    (hp : ∀ x, Band ℓ k (p x * a) (weight x)) (hq : ∀ x, Band ℓ k (q x * b) (weight x)) :
    CloseTo p q (ENNReal.ofReal (preError ℓ k)) := by
  have h : a * lower ℓ ^k ≤ b * upper ℓ ^k := by
    have hl := tsum_le_tsum fun x ↦ (hp x).1.trans (hq x).2
    rwa [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
      ENNReal.tsum_mul_right, p.tsum_coe, q.tsum_coe, one_mul, one_mul] at hl
  apply CloseTo.of_le_apply (preError_nonneg _ _)
  intro x
  apply (ENNReal.mul_le_mul_iff_left hb.ne' ht.ne).mp
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.pow_pos (upper_pos ℓ) (k+k)).ne'
    (ENNReal.pow_lt_top (upper_lt_top ℓ)).ne).mp
  calc
    _ = (q x*b) * (ENNReal.ofReal (1-preError ℓ k) * upper ℓ ^(k+k)) := by ac_rfl
    _ ≤ (q x*b) * lower ℓ ^(k+k) := mul_le_mul' le_rfl (relative_error ℓ k)
    _ = (q x*b*lower ℓ ^k)*lower ℓ ^k := by rw [pow_add]; ac_rfl
    _ ≤ (p x*a*upper ℓ ^k)*lower ℓ ^k := mul_le_mul' ((hq x).1.trans (hp x).2) le_rfl
    _ = (p x*upper ℓ ^k)*(a*lower ℓ ^k) := by ac_rfl
    _ ≤ (p x*upper ℓ ^k)*(b*upper ℓ ^k) := mul_le_mul' le_rfl h
    _ = p x*b*upper ℓ ^(k+k) := by rw [pow_add]; ac_rfl


end
end SigabaNeo.Lattices.Trapdoor.MP12

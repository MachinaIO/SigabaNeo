import PE.ExpLUT.Hiding
import PE.ExpLUT.MP12.KeyDistance

/-!
# Statistical cost of adaptive key queries

An adversary of cost at most `2^κ` incurs two additional losses, one for
real and one for simulated keys. Each is at most `2^{-κ}` at the sampler
precision. Together with the original loss these satisfy the bound
required by the decision game.
-/

set_option linter.unusedSectionVars false

namespace AdvancedCryptography.ExpLUT.MP12

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices Cslib Cslib.Probability AdvancedCryptography.PE
open AdvancedCryptography.PE.BranchingProgram Dim
open scoped ENNReal

/-! ### Absorbing the key loss -/

/-- **A per-key distance `2^{-64 κ}` over at most `2^κ` key queries**, counted on both sides,
is at most `2^{-κ}`. -/
theorem keyLoss_le {κ n : ℕ} {εK : ℝ≥0∞} (hκ : 1 ≤ κ) (hn : n ≤ 2 ^ κ)
    (hε : εK ≤ ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹) : 2 * ((n : ℝ≥0∞) * εK) ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹ := by
  have hn' : (n : ℝ≥0∞) ≤ 2 ^ κ := by exact_mod_cast hn
  have ha : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by norm_num)
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have e : 64 * κ = (κ + 1) + κ + (62 * κ - 1) := by omega
  calc 2 * ((n : ℝ≥0∞) * εK) ≤ 2 * (2 ^ κ * ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹) := by gcongr
    _ = ((2 : ℝ≥0∞) * 2⁻¹) ^ (κ + 1) * (2⁻¹ ^ κ * 2⁻¹ ^ (62 * κ - 1)) := by
        rw [ENNReal.inv_pow, e, mul_pow, pow_add, pow_add, pow_succ]
        ring
    _ ≤ 1 * (2⁻¹ ^ κ * 1) := by
        rw [h2, one_pow]
        gcongr
        exact pow_le_one₀ bot_le ha
    _ = ((2 : ℝ≥0∞) ^ κ)⁻¹ := by rw [one_mul, mul_one, ENNReal.inv_pow]

/-- **The key loss of an adversary within the budget**: for `A.costWith c ≤ 2^κ` (the budget of
`Hide.Split`) and a per-key distance `εK ≤ 2^{-64 κ}`, the term `2 · A.cost · εK` of
`advantage_le_key` is at most `2^{-κ}`. -/
theorem keyLoss_cost_le {κ : ℕ} (A : Program 3) (c : Fin 3 × Bits → ℕ) {εK : ℝ≥0∞} (hκ : 1 ≤ κ)
    (hA : A.costWith c ≤ 2 ^ κ) (hε : εK ≤ ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹) :
    2 * ((A.cost : ℝ≥0∞) * εK) ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹ :=
  keyLoss_le hκ ((A.cost_le_costWith c).trans hA) hε

/-- The real form of `keyLoss_cost_le`, as the term appears in `advantage_le_key`. -/
theorem keyLoss_cost_toReal_le {κ : ℕ} (A : Program 3) (c : Fin 3 × Bits → ℕ) {εK : ℝ≥0∞}
    (hκ : 1 ≤ κ) (hA : A.costWith c ≤ 2 ^ κ) (hε : εK ≤ ((2 : ℝ≥0∞) ^ (64 * κ))⁻¹) :
    2 * ((A.cost : ℝ≥0∞) * εK).toReal ≤ (((2 : ℝ≥0∞) ^ κ)⁻¹).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by simp)) (keyLoss_cost_le A c hκ hA hε)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

end AdvancedCryptography.ExpLUT.MP12

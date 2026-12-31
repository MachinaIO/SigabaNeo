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

/-- **Three losses of at most `2^{-κ}` are still small** for `decisionHard_of_split` (the
statistical loss and a key loss on each side of the reduction): from `κ ≥ 6`,
`4 · 2^κ · (s + t + u)² ≤ 1`. -/
theorem loss_small_add3 {s t u : ℝ≥0∞} {κ : ℕ} (hκ : 6 ≤ κ) (hs : s ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹)
    (ht : t ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹) (hu : u ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹) :
    4 * (2 : ℝ) ^ κ * (s + t + u).toReal ^ 2 ≤ 1 := by
  have hne : ((2 : ℝ≥0∞) ^ κ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
  have hr : ∀ {v : ℝ≥0∞}, v ≤ ((2 : ℝ≥0∞) ^ κ)⁻¹ → v.toReal ≤ ((2 : ℝ) ^ κ)⁻¹ := fun hv => by
    have := ENNReal.toReal_mono hne hv
    simpa [ENNReal.toReal_inv] using this
  have hs' := ne_top_of_le_ne_top hne hs
  have ht' := ne_top_of_le_ne_top hne ht
  have hu' := ne_top_of_le_ne_top hne hu
  have hstu : (s + t + u).toReal ≤ 3 * ((2 : ℝ) ^ κ)⁻¹ := by
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hs', ht'⟩) hu', ENNReal.toReal_add hs' ht']
    linarith [hr hs, hr ht, hr hu]
  have h0 : 0 ≤ (s + t + u).toReal := ENNReal.toReal_nonneg
  have hp : (0 : ℝ) < 2 ^ κ := by positivity
  have h64 : (36 : ℝ) ≤ 2 ^ κ := by
    calc (36 : ℝ) ≤ 2 ^ 6 := by norm_num
      _ ≤ 2 ^ κ := pow_le_pow_right₀ (by norm_num) hκ
  have hsq : (s + t + u).toReal ^ 2 ≤ (3 * ((2 : ℝ) ^ κ)⁻¹) ^ 2 := pow_le_pow_left₀ h0 hstu 2
  calc 4 * (2 : ℝ) ^ κ * (s + t + u).toReal ^ 2 ≤ 4 * 2 ^ κ * (3 * ((2 : ℝ) ^ κ)⁻¹) ^ 2 := by
        gcongr
    _ = 36 * ((2 : ℝ) ^ κ)⁻¹ := by field_simp; ring
    _ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hp]; exact h64

/-- The bound `2^{-n}` of a sampler stated in `ℝ`, as it is used here. -/
theorem ofReal_one_div_two_pow (n : ℕ) :
    ENNReal.ofReal (1 / 2 ^ n) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

/-- From a bound of the advantage by a loss plus a gap to the inequality of `Hide.Split`. -/
theorem sq_le_of_abs_le_add {a s d : ℝ} (h : |a| ≤ s + |d|) :
    a ^ 2 ≤ 2 * s ^ 2 + 2 * d ^ 2 := by
  have ha : a ^ 2 ≤ (s + |d|) ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_abs d, sq_nonneg (s - |d|)]

end AdvancedCryptography.ExpLUT.MP12

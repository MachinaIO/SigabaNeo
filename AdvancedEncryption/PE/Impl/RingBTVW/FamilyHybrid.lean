import PE.Impl.RingBTVW.Params.FamilyStat
import PE.Impl.RingBTVW.Params.FamilyRegistry
import PE.Impl.RingBTVW.HybridBounds

/-! # Statistical and computational budgets for the Ring-BTVW hybrid proof -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo SigabaNeo.Lattices AdvancedEncryption.PE
open scoped ENNReal

variable (n : ℕ)

noncomputable abbrev flooding := ((2 : ℝ≥0∞)^(490*scale n))⁻¹

theorem statistical :
    statTerm (config n) (digit_capacity n) (flooding n) ≤ ((2 : ℝ≥0∞)^(n+1))⁻¹ := by
  have hs := scale_pos n
  have hn := index_le n
  have drop : ∀ {e : ℕ}, 368*scale n ≤ e →
      ((2 : ℝ≥0∞)^e)⁻¹ ≤ ((2 : ℝ≥0∞)^(128+(n+1+3)))⁻¹ :=
    fun h => ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by omega))
  exact statTerm_le_gen _ _ Params.card_attrP.le ((delta_one n).trans (drop le_rfl))
    ((delta_six n).trans (drop le_rfl)) (drop (by omega))

/-- Two internal bits per index leave one bit per index for the public-header conversion. -/
theorem statistical_loss : 4 * (2 : ℝ)^(2*n) *
    (statTerm (config n) (digit_capacity n) (flooding n)).toReal^2 ≤ 1 :=
  stat_of_le (n+1) (statistical n) (by omega)

theorem quadratic_budget {C : ℕ → ℕ} {t : Growth} (h : CostLe C t) (ht : t < Growth.linearExponent) :
    ∀ᶠ n : ℕ in Filter.atTop, 64 * ((2 : ℝ)^(2*n))^2 * C n ≤ 2^(7*n) := by
  filter_upwards [eventually_quad_budget h ht, Filter.eventually_ge_atTop 0] with n hn _
  calc 64 * ((2 : ℝ)^(2*n))^2 * C n = (64 * ((2 : ℝ)^n)^2 * C n) * 2^(2*n) := by
         rw [show 2*n = n+n by omega, pow_add]; ring
       _ ≤ (2 : ℝ)^(4*n) * 2^(2*n) := by gcongr
       _ ≤ (2 : ℝ)^(7*n) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

end AdvancedEncryption.RingBTVW.Family

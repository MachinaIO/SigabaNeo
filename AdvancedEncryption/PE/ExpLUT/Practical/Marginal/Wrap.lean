import PE.ExpLUT.Practical.Marginal.Test

namespace AdvancedEncryption.ExpLUT.Practical.Source.Marginal
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {ι : Type} [Fintype ι] {p : Params}

theorem cast_small {q : ℕ} [NeZero q] (z : ℤ) (hz : 2 * |z| < (q:ℤ)) :
    (z : ZMod q).valMinAbs = z := by
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by linarith [neg_abs_le z],by linarith [le_abs_self z]⟩

theorem cast_lower {q : ℕ} [NeZero q] (z : ℤ) {D : ℝ} (hd : 0 < D) :
    probe D z ≤ probe D (z : ZMod q).valMinAbs := by
  have he : |(z : ZMod q).valMinAbs| ≤ |z| := by
    by_cases hz : 2 * |z| < (q:ℤ)
    · rw [cast_small z hz]
    · have h := (z : ZMod q).natAbs_valMinAbs_le
      rw [← Int.natCast_natAbs]
      omega
  have h : |((z : ZMod q).valMinAbs:ℝ)| ≤ |(z:ℝ)| := by exact_mod_cast he
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hh := div_le_div_of_nonneg_right (sq_le_sq.mpr h) hd.le
  linarith

/-- A second broad test pays for any wrap, pointwise. -/
theorem cast_upper {q : ℕ} [NeZero q] (hq : 10^90 ≤ q) (z : ℤ) {D : ℝ} (hd : 0 < D) :
    probe D (z : ZMod q).valMinAbs + ENNReal.ofReal 2 * probe (10^80) z ≤
      probe D z + ENNReal.ofReal 2 := by
  by_cases hz : 2 * |z| < (q:ℤ)
  · rw [cast_small z hz]
    exact add_le_add le_rfl ((mul_le_mul_right (probe_le (by norm_num) _) _).trans_eq (mul_one _))
  have he : (10:ℝ)^90 ≤ 2 * |(z:ℝ)| := by
    exact_mod_cast (show (10:ℤ)^90 ≤ 2*|z| by omega)
  have hh := pow_le_pow_left₀ (by norm_num) he 2
  rw [mul_pow,sq_abs] at hh
  have hl : 2 ≤ Real.exp (((z:ℝ)^2 / 10^80)/2) :=
    le_trans (by linarith only [hh]) (Real.add_one_le_exp _)
  have hu : 2 * bell (10^80) z ≤ 1 := by
    rw [bell, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),one_mul]
    exact hl
  refine le_trans ?_ le_add_self
  have h := bell_le hd ((z : ZMod q).valMinAbs : ℝ)
  unfold probe
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (bell_pos _ _).le
    (mul_nonneg (by norm_num) (bell_pos _ _).le)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A one-sided displacement estimate from the exponential tangent. -/
theorem bell_shift {B D x y : ℝ} (hb : 0 < B) (hd : 2*B^2 ≤ D)
    (he : |x-y| ≤ 52/10^16*B) :
    bell D x ≤ bell D y + 52/10^16 := by
  have hp : 0 < D := by nlinarith
  let d := 52/10^16*B
  have h : 0 < d := by unfold d; positivity
  have ht : y^2 ≤ (|x|+d)^2 := by
    have h₁ : |y| ≤ |x|+d := (abs_sub_abs_le_abs_sub y x |> fun t => by
      rw [abs_sub_comm] at t; change |x-y| ≤ d at he; linarith)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂ : y^2 - x^2 ≤ 52/10^16 * (2*D + x^2) := by
    rw [add_sq,sq_abs] at ht
    unfold d at ht
    nlinarith only [ht,sq_nonneg (|x|-B),sq_abs x,hd,sq_nonneg B]
  have hl : bell D x * ((x^2/D)/2+1) ≤ 1 := by
    rw [bell,neg_div,Real.exp_neg,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _), one_mul]
    exact Real.add_one_le_exp _
  have e : bell D x * (-(y^2 / D)/2 - -(x^2 / D)/2 + 1) ≤ bell D y := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (bell_pos _ _).le).trans_eq ?_
    unfold bell
    rw [← Real.exp_add,add_sub_cancel]
  have hh : (y^2 / D)/2 - (x^2 / D)/2 ≤ 52/10^16 * ((x^2/D)/2+1) := by
    field_simp
    linarith
  linarith only [hl,e,mul_le_mul_of_nonneg_left hh (bell_pos D x).le]

end
end AdvancedEncryption.ExpLUT.Practical.Source.Marginal

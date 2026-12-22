import PE.ExpLUT.Practical.Stability.Online

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! A quarter-index seed tests the precision of forward quantization.
The exact angle is π/4 up to an integer number of quarter turns. -/
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}

open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

def Band (a : ℝ) := 707106/10^6 ≤ |a| ∧ |a| ≤ 707107/10^6

private theorem quarter (d k q : ℕ) (he : (k:ℝ) * angle d = Real.pi/4) :
    let z := Complex.I^q * exactRoot d ^ k
    |z.re| = Real.sqrt 2 / 2 ∧ |z.im| = Real.sqrt 2 / 2 := by
  induction q with
  | succ q ih =>
    rw [pow_succ', mul_assoc]
    have rot (a : ℂ) : (Complex.I*a).re = -a.im ∧ (Complex.I*a).im = a.re := by simp [Complex.mul_re, Complex.mul_im]
    dsimp only
    rw [(rot _).1, (rot _).2, abs_neg]; exact ⟨ih.2, ih.1⟩
  | zero =>
    have h (a : ℝ) : Complex.exp (a * Complex.I) =
        ⟨Real.cos a, Real.sin a⟩ := by
      rw [Complex.exp_mul_I]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    have e : exactRoot d = Complex.exp (angle d * Complex.I) := (h _).symm
    dsimp only
    rw [pow_zero, one_mul, e, ← Complex.exp_nat_mul, ← mul_assoc,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, he, h]
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2/2)]

theorem root_band (P : Profile p) (d : ℕ) (k : Fin p.n)
    (ht : TableOK P (idealRoots p d)) (j : Fin p.n)
    (he : ((((2*j.val+1)*k.val) % (2*p.n) % (p.n/2) : ℕ):ℝ) * angle d = Real.pi/4) :
    Band (P.roots j k).re ∧ Band (P.roots j k).im := by
  let w := idealRoots p d j k
  have e : |w.re| = Real.sqrt 2/2 ∧ |w.im| = Real.sqrt 2/2 :=
    quarter d _ (((2*j.val+1)*k.val) % (2*p.n) / (p.n/2)) he
  have aux (a b : ℝ) (h : |a-b| ≤ 1/10^9) (hb : |b| = Real.sqrt 2/2) : Band a := by
    have hh := abs_le.mp ((abs_abs_sub_abs_le_abs_sub a b).trans h)
    rw [hb] at hh
    have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    unfold Band
    constructor <;> nlinarith [Real.sqrt_nonneg 2]
  exact ⟨aux _ w.re ((Complex.abs_re_le_norm (P.roots j k - w)).trans (ht j k)) e.1,
    aux _ w.im ((Complex.abs_im_le_norm (P.roots j k - w)).trans (ht j k)) e.2⟩

private theorem qabs (a : ℝ) (h : Band a) :
    1/2 * LDL.ulp 64 ≤ a * (quantize 64 (a*(2/2^48)) - 2 * quantize 64 (a*(1/2^48))) := by
  have truncNeg (x : ℝ) : trunc (-x) = -trunc x := by
    rcases lt_trichotomy x 0 with h | h | h
    · simp [trunc,h.le,h.not_ge]
    · simp [trunc,h]
    · simp [trunc,h.le,h.not_ge]
  have aux (b : ℝ) (hl : 707106/10^6 ≤ b) (hu : b ≤ 707107/10^6) :
      1/2 * LDL.ulp 64 ≤ b * (quantize 64 (b*(2/2^48)) - 2 * quantize 64 (b*(1/2^48))) := by
    have hb : 0 < b := by linarith
    have h₁ : ⌊b*(1/2^48)*2^64⌋ = (46340:ℤ) := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    have h₂ : ⌊b*(2/2^48)*2^64⌋ = (92681:ℤ) := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    unfold quantize decode trunc
    rw [ite_eq_left (by positivity), ite_eq_left (by positivity), h₁, h₂]
    norm_num [LDL.ulp]
    linarith
  have hh := aux |a| h.1 h.2
  rcases le_total 0 a with ha|ha
  · rwa [abs_of_nonneg ha] at hh
  · rw [abs_of_nonpos ha] at hh
    unfold quantize decode at hh ⊢
    simp only [neg_mul, truncNeg, Int.cast_neg] at hh
    linarith

def bottomTerm (z : ℂ) (r t : ℝ) :=
  (LDL.times 64 (conj z) (LDL.roundC 64
    (LDL.roundC 64 (z * ((t/2^48:ℝ):ℂ)) * (r:ℂ)))).re

theorem term_defect (z : ℂ) (r : ℝ) (h : Band z.re ∧ Band z.im) (hr : 1000000 ≤ r) :
    900000 * LDL.ulp 64 ≤ bottomTerm z r 2 - 2 * bottomTerm z r 1 := by
  let w (t : ℝ) := LDL.roundC 64 (z * ((t/2^48:ℝ):ℂ))
  let v (t : ℝ) := (conj z * (w t * (r:ℂ))).re
  have hz : ‖z‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [h.1.2,h.2.2])
  have hv (t : ℝ) : |bottomTerm z r t - v t| ≤ 8 * LDL.ulp 64 := by
    let y := w t * (r:ℂ)
    change |(LDL.times 64 (conj z) (LDL.roundC 64 y)).re - (conj z * y).re| ≤ _
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ((norm_sub_le_norm_sub_add_norm_sub _
      (conj z * LDL.roundC 64 y) _).trans ?_)
    rw [← mul_sub, norm_mul, Complex.norm_conj]
    have := mul_le_mul hz (round_err 64 y) (norm_nonneg _) (by norm_num)
    linarith [times_err 64 (conj z) (LDL.roundC 64 y)]
  have he : 1000000 * LDL.ulp 64 ≤ v 2 - 2*v 1 := by
    have h₁ := mul_le_mul_of_nonneg_right (add_le_add (qabs z.re h.1) (qabs z.im h.2))
      (by linarith : 0 ≤ r)
    simp only [v, w, LDL.roundC, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
    linarith only [h₁, mul_le_mul_of_nonneg_right hr (by unfold LDL.ulp; positivity : 0 ≤ LDL.ulp 64)]
  have hp : 0 < LDL.ulp 64 := by unfold LDL.ulp; positivity
  linarith [(abs_le.mp (hv 2)).1, (abs_le.mp (hv 1)).2]

end
end AdvancedEncryption.ExpLUT.Practical.Stability

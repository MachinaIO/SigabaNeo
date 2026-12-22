import PE.ExpLUT.Practical.FastTransform.Covariance
import PE.ExpLUT.Practical.FastTransform.Seed

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable {s γ K L U e t h g b δ : ℝ}

variable {N : ℕ} {u : Accuracy} {C D : ℝ}
open Strict
theorem fast_stability (d : ℕ) [NeZero p.q] (I : Input p) (P : Profile p) {M : ℕ} (sz : Sizes P M)
    (h : (∃ z, Room P z u N ∧ Op I.T z) ∧ Domain I P ∧ Error d u I P (perUnit (linearMapQ d I P)) ∧ Residual u I P (linearMapQ d I P) N) (a : TraceBudget p u N D C)
    (hg' : 20.9 ≤ variance P.roundingStd) :
    CloseTo (untruncated (fastScheme d I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (avgCost u.c C)) := by
  obtain ⟨⟨s,r,ha⟩,hd,hc,he⟩ := h
  have h₁ := compare_centers d u I P _ sz.grid_eq hg' sz.dim hc
  have cp := positive u
  let B := linearMapQ d I P
  have hp := sigma_pos P
  have ht := P.roundingPos
  have hg := P.gadgetPos
  have hd' := margin_pos (variance_pos hp) hd
  have hr := residual_near I P B N he
  obtain ⟨hf,hu⟩ := interval I P ha r hr
  have hz := seed_wide sz.width (by norm_num [variance, grid]) sz.upper hu
  have hn : Fintype.card (Coordinate p) ≤ 2^24 := by
    simpa [Coordinate, Params.mB] using sz.dim
  have pd := shape_pos (perUnit B) (variance_pos ht) (variance_pos grid_pos)
  have fin := finite_of_upper pd (show 0 < 2*p.sigma by positivity) hu
  have h₂ := linear_tv grid_pos ht _ sz.width hn hz (by simpa [Seed] using sz.dim) fin
  have hb : (N:ℝ)^2 * ((target I P)⁻¹).trace ≤ 0.999*D := by
    refine thin_trace hd' hf.2 ha (by positivity) (variance_pos hp) (variance_pos hg).le ?_
    have hdom : variance P.gadgetStd * (1+s^2) ≤ variance p.sigma := by
      linarith [r.dom, variance_pos hp]
    have hh : (Fintype.card (BoxGaussian.Digit p):ℝ) = p.tau*p.n := by
      simp [BoxGaussian.Digit]
    rw [hh]
    linarith only [a.dim,mul_le_mul_of_nonneg_right hdom (show 0 ≤ (p.tau:ℝ)*p.n by positivity)]
  unfold target at hb
  have hx := mul_le_mul_of_nonneg_left (trace_transfer pd hd' hf.1 hr r.small) (sq_nonneg (N:ℝ))
  have h₃ := trace_hellinger (D := D) pd hd' hf.1 hf.2 (by linarith only [hx,hb])
    (by linarith only [hb,a.dp]) hr a.hd r.small r.long hn fin (weight_finite hp hg hd')
    a.dp a.pos a.high a.est
  rw [Convolution.reference_eq hp hg hd']
  apply (h₁.trans ((h₂.trans h₃).map projectCol)).mono
  have dp := a.pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_rfl

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

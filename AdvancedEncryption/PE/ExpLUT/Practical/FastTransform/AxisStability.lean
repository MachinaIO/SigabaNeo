import PE.ExpLUT.Practical.FastTransform.Calibration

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
theorem axis_stability [NeZero p.q] (I : Input p) (P : Profile p) {M : ℕ} (sz : Sizes P M)
    (h : (∃ z, Room P z u N ∧ Op I.T z) ∧ Domain I P ∧ Error 14 u I P (perUnit (linearMapQ 14 I P)) ∧ Residual u I P (linearMapQ 14 I P) N)
    (a : Frobenius (fastCov I P) (target I P) N D)
    (hn' : (N:ℝ)^2 ≤ 10^20) (dp : 0 ≤ D) (cl : 0 < C) (cu : C ≤ 1)
    (est : smooth*(1-C^2) + axisLoss D ≤ 1)
    (hg' : 20.9 ≤ variance P.roundingStd) :
    CloseTo (untruncated (fastScheme 14 I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (avgCost u.c C)) := by
  obtain ⟨⟨s,r,ha⟩,hd,hc,he⟩ := h
  have h₁ := compare_centers 14 u I P _ sz.grid_eq hg' sz.dim hc
  have cp := positive u
  let B := linearMapQ 14 I P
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
  have h₃ := axis_tv pd hd' hf.1 hf.2 a hn' hr r.small r.long hn fin
    (weight_finite hp hg hd') dp cl cu est
  rw [Convolution.reference_eq hp hg hd']
  apply (h₁.trans ((h₂.trans h₃).map projectCol)).mono
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_rfl

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

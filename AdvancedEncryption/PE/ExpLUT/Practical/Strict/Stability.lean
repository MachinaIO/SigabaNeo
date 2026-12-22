import PE.ExpLUT.Practical.Strict.Overlap
import PE.ExpLUT.Practical.Strict.Residual

namespace AdvancedEncryption.ExpLUT.Practical.Source.Strict
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m d : ℕ}
variable {s γ K L U e t h g b δ : ℝ}

variable {u : Accuracy} {N : ℕ} {C D : ℝ}

structure TraceBudget (p : Params) (u : Accuracy) (N : ℕ) (D C : ℝ) : Prop where
  hd : 0 < u.d
  pos : 0 < C
  high : C ≤ 1
  dp : 0 ≤ D
  dim : (N:ℝ)^2 * Fintype.card (Coordinate p) + variance p.sigma * (p.tau*p.n:ℝ) ≤
    variance p.sigma * (0.999*D)
  est : smooth*(1-C^2) + traceLoss u D ≤ 1

theorem via_trace [NeZero p.q] (I : Input p) (P : Profile p) {M : ℕ} (sz : Sizes P M)
    (h : Sharp I P u N) {c : ℝ} (cp : 0 < c) (a : TraceBudget p u N D C)
    (h₁ : CloseTo (untruncated (scheme I P))
      ((linearLaw grid_pos P.roundingPos (perUnit (matrix I P))).map projectCol)
      (ENNReal.ofReal (0.155*c) + ENNReal.ofReal (1/2^96))) :
    CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (avgCost c C)) := by
  obtain ⟨⟨s,r,ha⟩,hd,_,he⟩ := h
  let B := matrix I P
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

theorem budget : TraceBudget calendar accuracy 78050000 1352000 (85/10^9) := by
  constructor <;> norm_num [accuracy,variance,Coordinate,calendar,smooth,traceLoss]

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_stability (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (untruncated (scheme I calendarProfile)) (Convolution.reference calendarProfile.gadgetStd I.T)
      (ENNReal.ofReal (avgCost (68/10^9) (85/10^9))) := by
  have he := estimates I _ rfl rfl rfl rfl rfl rfl rfl calendar_table_bound calendar_mix ha calendar_surrogate
  have hm := calendar_avg_cond I _ rfl rfl rfl rfl rfl rfl rfl calendar_table_bound ha calendar_surrogate
  exact via_trace I _ calendar_sizes he (by norm_num) budget
    (center_average I _ calendar_sizes.grid_eq width_ok calendar_sizes.dim he.2.2.1 (by norm_num) hm)

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict

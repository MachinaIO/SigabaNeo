import PE.ExpLUT.Practical.Stability.Margin
import PE.ExpLUT.Practical.Stability.Covariance
import PE.ExpLUT.Practical.Stability.Seeds

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Stability at the project boundary uses deterministic conditions before
sampling. B maps decoded white values, and perUnit maps raw integer seeds. -/
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}

def perUnit (B : Transform p) : Transform p := ((grid:ℝ)⁻¹) • B

def target (I : Input p) (P : Profile p) :=
  cov (operator I.T) (variance p.sigma) (variance P.gadgetStd)

def Domain (I : Input p) (P : Profile p) :=
  Stability.Margin (operator I.T) (variance p.sigma) (variance P.gadgetStd)

/-- Deterministic covariance error, expressed at the transform before rounding. -/
def Residual (u : Accuracy) (I : Input p) (P : Profile p) (B : Transform p) (N : ℕ) :=
  ∀ y, |((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) -
    quad (BoxGaussian.shape I.T (variance p.sigma - variance P.roundingStd)
      (variance P.gadgetStd)) y| ≤ (N:ℝ)^2 * u.d * (y ⬝ᵥ y)

variable {u : Accuracy}

theorem exact_residual (I : Input p) (P : Profile p) (B : Transform p) (N : ℕ)
    (he : B * Bᵀ + variance P.roundingStd • (1 : BoxGaussian.Shape p) =
      BoxGaussian.shape I.T (variance p.sigma) (variance P.gadgetStd)) : Residual u I P B N := by
  intro y
  have hh : B * Bᵀ = BoxGaussian.shape I.T
      (variance p.sigma - variance P.roundingStd) (variance P.gadgetStd) := by
    rw [← cov_eq] at he ⊢
    rw [eq_sub_iff_add_eq.mpr he, cov, cov, sub_smul]
    abel
  rw [← hh, quad, ← mulVec_mulVec, dotProduct_mulVec y B, ← mulVec_transpose, sub_self, abs_zero]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) u.nonneg) (dot_nonneg _)

theorem residual_near (I : Input p) (P : Profile p) (B : Transform p) (N : ℕ)
    (he : Residual u I P B N) :
    Nearby u (shape (perUnit B) (variance P.roundingStd) (variance grid)) (target I P) N := by
  intro y
  have h := he y
  rw [← cov_eq, cov_quad] at h
  rw [shape_quad, target, cov_quad, perUnit, transpose_smul, smul_mulVec, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have e (a : ℝ) : variance grid * ((grid:ℝ)⁻¹ * ((grid:ℝ)⁻¹ * a)) = a := by
    have hg : 0 < (grid:ℝ) := by exact_mod_cast grid_pos
    unfold variance; field_simp
  rw [e]
  convert h using 2
  ring

structure Sizes (P : Profile p) (N : ℕ) : Prop where
  grid_eq : P.grid = 48
  width : 16 ≤ variance P.roundingStd
  dim : p.mB * p.n ≤ 2^24
  lower : 128 * (N:ℝ)^2 ≤ variance p.sigma
  upper : variance (2*p.sigma) ≤ variance grid / 4
  gadget : 2048 ≤ Real.pi * variance P.gadgetStd

variable [NeZero p.q]

def charge (p : Params) (u : Accuracy) : ℝ :=
  (3*u.c/4 + 1/2^96) + (1/2^100 + 16 * ((p.mB*p.n : ℕ) : ℝ) * u.d)

theorem scaled (I : Input p) (P : Profile p) {N : ℕ} (sz : Sizes P N)
    (hd : Domain I P) (B : Transform p) (hc : ErrorBound u I P (perUnit B))
    (he : Residual u I P B N) :
    CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T) (ENNReal.ofReal (charge p u)) := by
  have hp := sigma_pos P
  have ht := P.roundingPos
  have hg := P.gadgetPos
  have hd' := margin_pos (variance_pos hp) hd
  have hr := residual_near I P B N he
  have hu := Stability.upper sz.lower (variance_pos hg) hr
  have hf := floors sz.lower (margin_lower hd) hr
  have hz := seed_wide sz.width (by norm_num [variance, grid]) sz.upper hu
  have hn : Fintype.card (Coordinate p) ≤ 2^24 := by
    simpa [Coordinate, Params.mB] using sz.dim
  have h₁ := center_bound u I P _ sz.grid_eq sz.width sz.dim hc
  have pd := shape_pos (perUnit B) (variance_pos ht) (variance_pos grid_pos)
  have fin := finite_of_upper pd (show 0 < 2*p.sigma by positivity) hu
  have h₂ := linear_tv grid_pos ht _ sz.width hn hz (by simpa [Seed] using sz.dim) fin
  have h₃ := covariance_tv pd hd' hf.1 hf.2 hr fin (weight_finite hp hg hd')
  rw [Convolution.reference_eq hp hg hd']
  apply (h₁.trans ((h₂.trans h₃).map projectCol)).mono
  have cp := positive u
  have dp := u.nonneg
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show Fintype.card (Coordinate p) = p.mB*p.n by simp [Coordinate,Params.mB]]
  exact le_rfl

theorem stability (I : Input p) (P : Profile p) {N : ℕ} (sz : Sizes P N)
    (hd : Domain I P) (B : Transform p) (hc : ErrorBound strict I P (perUnit B))
    (he : Residual strict I P B N) :
    CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T) (ENNReal.ofReal ε) := by
  apply (scaled I P sz hd B hc he).mono
  apply ENNReal.ofReal_le_ofReal
  have hn : ((p.mB*p.n : ℕ):ℝ) ≤ 2^24 := by exact_mod_cast sz.dim
  unfold charge strict ε
  dsimp only
  linarith

theorem analytic (I : Input p) (P : Profile p) {N : ℕ} (sz : Sizes P N)
    (hd : Domain I P) (B : Transform p) (hc : ErrorBound strict I P (perUnit B))
    (he : Residual strict I P B N) (hf : P.gadget.f = 64)
    (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e) (hn : p.n*p.tau ≤ 2^20) :
    Analytic I {P with reference := fun _ => Convolution.reference P.gadgetStd I.T} := by
  have h := Gadget.density I {P with reference := fun _ => Convolution.reference P.gadgetStd I.T} hw hn
  have hb := variance_pos (sigma_pos P)
  have hg := variance_pos P.gadgetPos
  have ht := comparison I P (by rw [← cov_eq]; exact margin_pos hb hd)
    (margin_wide hb hg sz.gadget hd) (by rw [Nat.mul_comm]; omega)
  exact analytic_of_density I _ h (fun x _ => ht x) (stability I P sz hd B hc he) hf hw hn

end
end AdvancedEncryption.ExpLUT.Practical.Stability

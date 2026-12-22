import PE.ExpLUT.Practical.Stability.Adjoint
import PE.ExpLUT.Practical.Stability.Column

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Split covariance loss into the real Fourier table, the algorithmic
LDL bound, and the decoded block model. No measured Gram residual is assumed. -/
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}

open scoped ComplexConjugate

theorem form_error {n : ℕ} (A B : LDL.Mat n) (x : LDL.Vec n) :
    |LDL.form A x - LDL.form B x| ≤ LDL.frobenius A B * LDL.energy x := by
  unfold LDL.form
  rw [← Complex.sub_re]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  let f (i : Fin n × Fin n) := ‖A i.1 i.2 - B i.1 i.2‖
  let g (i : Fin n × Fin n) := ‖x i.1‖ * ‖x i.2‖
  calc
    _ ≤ ∑ i, f i * g i := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [f, g, norm_mul, Complex.norm_conj]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
      have he : (∑ i, f i ^ 2) = LDL.frobenius A B ^ 2 := by
        rw [Fintype.sum_prod_type, LDL.frobenius, Real.sq_sqrt (by positivity)]
      have hg : (∑ i, g i ^ 2) = LDL.energy x ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [g, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, LDL.energy]
        ring
      rw [he, hg, ← mul_pow] at h
      exact le_of_sq_le_sq h (by unfold LDL.frobenius LDL.energy; positivity)

variable (I : Input p) (P : Profile p)

def frameLoss (w : Spectrum p) :=
  |whiteAdj P w ⬝ᵥ whiteAdj P w - (p.n:ℝ) * ∑ j, ∑ a, ‖w a j‖^2|

def modeled (y : Coordinate p → ℝ) :=
  let u := pull P y
  (p.n : ℝ) * ∑ j, (LDL.form (LDL.covariance (base P) (alpha P) (block I P j)) (left u j) +
    LDL.energy (bot I P u j))

def modelLoss (y : Coordinate p → ℝ) :=
  |modeled I P y - quad (BoxGaussian.shape I.T (variance p.sigma - variance P.roundingStd)
    (variance P.gadgetStd)) y|

def factorLoss (γ : ℝ) (y : Coordinate p → ℝ) :=
  (p.n:ℝ) * ∑ j, LDL.totalError p.mBar p.tau (bits P) γ (base P) (alpha P) *
    LDL.energy (left (pull P y) j)

theorem blocks_covariance {γ s : ℝ} (h : SpectralSampler.Margin I P γ s) (y : Coordinate p → ℝ) :
    |(p.n:ℝ) * (∑ j, ∑ a, ‖back I P (pull P y) a j‖^2) - modeled I P y| ≤
    factorLoss P γ y := by
  unfold modeled factorLoss
  dsimp only
  rw [← mul_sub, abs_mul, Nat.abs_cast, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.sum_sum_type]
  change |LDL.energy (top I P (pull P y) j) + LDL.energy (bot I P (pull P y) j) - _| ≤ _
  rw [top_energy, add_sub_add_right_eq_sub]
  refine (form_error _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (by unfold LDL.energy; positivity))
  exact (LDL.trapdoor (bits P) h.coeff h.pos (h.bound j) h.gap h.precision).2.2

structure SourceBounds (u : Accuracy) (N : ℕ) (γ s : ℝ) : Prop where
  margin : SpectralSampler.Margin I P γ s
  online : ∑ i, (componentLoss I P i)^2 ≤ 2*u.c^2
  offline : ∀ y, frameLoss P (back I P (pull P y)) + factorLoss P γ y + modelLoss I P y ≤
    (N:ℝ)^2 * u.d * (y ⬝ᵥ y)

variable {N : ℕ} {u : Accuracy} {γ s : ℝ}

theorem covariance_source (h : SourceBounds I P u N γ s) : Residual u I P (matrix I P) N := by
  intro y
  rw [transpose_eq]
  refine le_trans ?_ (h.offline y)
  refine (abs_sub_le _ (modeled I P y) _).trans (add_le_add ?_ le_rfl)
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (blocks_covariance I P h.margin y))

variable [NeZero p.q]

theorem source_stability (sz : Sizes P N) (hd : Domain I P) (hs : Surrogate P)
    (h : SourceBounds I P u N γ s) :
    CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (charge p u)) :=
  scaled I P sz hd (matrix I P) (center_source I P hs.whiteGrid hs.seed h.online)
    (covariance_source I P h)

theorem source_column (sz : Sizes P N) (hd : Domain I P) (hs : Surrogate P)
    (h : SourceBounds I P u N γ s)
    (hf : P.gadget.f = 64) (hw : ∀ e : GPV.Event p, 8 ≤ GPV.width P.gadget.s e)
    (hn : p.n*p.tau ≤ 2^20) (D : BlockSampler.Tables p) (ht : Trials I P D) :
    CloseTo (FiniteSampler.column I P D).law ((ideal I P.ok).map some)
      (ENNReal.ofReal (columnCharge p u)) :=
  column I P sz hd (matrix I P) (center_source I P hs.whiteGrid hs.seed h.online)
    (covariance_source I P h) hf hw hn hs D ht

end
end AdvancedEncryption.ExpLUT.Practical.Stability

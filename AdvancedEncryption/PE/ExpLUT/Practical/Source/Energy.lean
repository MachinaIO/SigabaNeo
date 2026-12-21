import PE.ExpLUT.Practical.Source.Block

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {I : Input p} {P : Profile p} {A : Data p} {d : ℕ} {e t s γ K L : ℝ}

theorem stack_bound (hs : 0 < s) (h : LDL.SpectralBound (liftData A) s)
    (x : Top p) (y : Bot p) :
    (response A x + y) ⬝ᵥ (response A x + y) ≤ (1+s^2)*(x ⬝ᵥ x+y ⬝ᵥ y) := by
  let z := response A x
  have hz : z ⬝ᵥ z ≤ s^2*(x ⬝ᵥ x) := by simpa [z,dotProduct,sq] using response_bound h x
  have hn := dot_nonneg (z - s^2 • y)
  change (z + y) ⬝ᵥ (z + y) ≤ _
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    add_dotProduct,dotProduct_add] at hn ⊢
  apply (mul_le_mul_iff_right₀ (show 0 < s^2 by positivity)).mp
  linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg s)]

def topAt (y : Coordinate p → ℝ) (i : Fin p.n) (a : Fin p.mBar) := y (.inl a,i)
def botAt (y : Coordinate p → ℝ) (i : Fin p.n) (k : Fin p.tau) := y (.inr k,i)

theorem reindex (y : Coordinate p → ℝ) :
    y ⬝ᵥ y = ∑ i, (topAt y i ⬝ᵥ topAt y i + botAt y i ⬝ᵥ botAt y i) := by
  rw [dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_sum_type _

theorem stack_dot (hf : Flat I.T A) (y : Coordinate p → ℝ) :
    ((operator I.T)ᵀ *ᵥ y) ⬝ᵥ ((operator I.T)ᵀ *ᵥ y) =
    ∑ i, (response A (topAt y i) + botAt y i) ⬝ᵥ (response A (topAt y i) + botAt y i) := by
  rw [dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [output hf,botAt,dotProduct,Pi.add_apply]
  rfl

theorem op_bound (hs : 0 < s) (ha : Allowed I.T s) (y : Coordinate p → ℝ) :
    ((operator I.T)ᵀ *ᵥ y) ⬝ᵥ ((operator I.T)ᵀ *ᵥ y) ≤ (1+s^2)*(y ⬝ᵥ y) := by
  obtain ⟨A,hf,h⟩ := ha
  rw [stack_dot hf,reindex,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => stack_bound hs h _ _

theorem domain (hs : 0 < s) (ha : Allowed I.T s)
    (hm : 64*variance P.gadgetStd*(1+s^2) ≤ 63*variance p.sigma) : Domain I P := by
  intro y
  exact (mul_le_mul_of_nonneg_left (op_bound hs ha y) (by unfold variance; positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm (dot_nonneg y))

theorem block_energy (hf : Flat I.T A) (c : Scalars P s γ K L)
    (h : LDL.SpectralBound (liftData A) s) (y : Coordinate p → ℝ) :
    |applyBlocks P A y ⬝ᵥ applyBlocks P A y -
      quad (BoxGaussian.shape I.T (pre P) (variance P.gadgetStd)) y| ≤ localCost s K L*(y ⬝ᵥ y) := by
  rw [← cov_eq,cov_quad,stack_dot hf,reindex,reindex]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    block_error c h (topAt y i) (botAt y i))

theorem residual {N : ℕ} {u : Accuracy} (ha : Allowed I.T s) (c : Scalars P s γ K L)
    (ht : Table P d e) (hs : p.n*e^2 ≤ t^2) (hp : 0 < t) (hu : t ≤ 1/1000)
    (hb : 4.02*t*(pre P + localCost s K L) + localCost s K L ≤ (N:ℝ)^2*u.d) :
    Residual u I P (matrix I P) N := by
  obtain ⟨A,hf,h⟩ := ha
  intro y
  have he := block_energy hf c h y
  have hm := (abs_le.mp he).2
  rw [← cov_eq,cov_quad] at hm
  have hz : applyBlocks P A y ⬝ᵥ applyBlocks P A y ≤ (pre P + localCost s K L)*(y ⬝ᵥ y) := by
    linarith [mul_nonneg (variance_pos P.gadgetPos).le (dot_nonneg ((operator I.T)ᵀ *ᵥ y))]
  refine (abs_sub_le _ _ _).trans ((add_le_add (transform_energy hf ht hs hp hu y) he).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) le_rfl).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hb (dot_nonneg y)

end
end AdvancedEncryption.ExpLUT.Practical.Source

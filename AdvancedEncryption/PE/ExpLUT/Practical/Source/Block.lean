import PE.ExpLUT.Practical.Source.Action
import PE.ExpLUT.Practical.Source.Decode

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

def pre (P : Profile p) := variance p.sigma - variance P.roundingStd

/-- Bounds involving only the scalar parameters. The Frobenius allowance is
computed from the public LDL recursion, independently of the trapdoor. -/
structure Scalars (P : Profile p) (s γ K L : ℝ) : Prop where
  f : bits P = 64
  pos : 0 < γ
  coeff : 0 ≤ alpha P
  bottom_pos : 0 < bottom P
  gap : γ ≤ base P - alpha P * s^2
  precision : LDL.Ready p.mBar p.tau (bits P) γ (base P) (alpha P)
  cost : LDL.totalError p.mBar p.tau (bits P) γ (base P) (alpha P) ≤ K
  kp : 0 ≤ K
  lp : 0 ≤ L
  b : |base P - pre P| ≤ L
  g : |(SpectralSampler.cross P)^2 - alpha P + variance P.gadgetStd| ≤ L
  root : |(bottomRoot P)^2 - pre P + variance P.gadgetStd| ≤ L
  product : |bottomRoot P * SpectralSampler.cross P + variance P.gadgetStd| ≤ L

variable {A : Data p} {P : Profile p} {s γ K L : ℝ}

theorem real_gram (P : Profile p) (A : Data p) (x : Top p) :
    LDL.form (LDL.gram (bits P) (factorAt P A)) (fun i => (x i:ℂ)) =
      upperPart P A x ⬝ᵥ upperPart P A x := by
  unfold LDL.form LDL.gram
  simp only [entry_eq,Complex.conj_ofReal,← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_re,dotProduct,upperPart]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k j => ∑ i, entry P A i k * x i * (entry P A j k * x j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem top_error (c : Scalars P s γ K L) (h : LDL.SpectralBound (liftData A) s)
    (x : Top p) :
    |upperPart P A x ⬝ᵥ upperPart P A x -
      (base P * (x ⬝ᵥ x) - alpha P * (response A x ⬝ᵥ response A x))| ≤ K * (x ⬝ᵥ x) := by
  have hf := (LDL.trapdoor (bits P) c.coeff c.pos h c.gap c.precision).2.2.trans c.cost
  have he := (form_error (LDL.gram (bits P) (factorAt P A))
    (LDL.covariance (base P) (alpha P) (liftData A)) (fun i => (x i:ℂ))).trans
      (mul_le_mul_of_nonneg_right hf (by unfold LDL.energy; positivity))
  rw [real_gram,LDL.covariance_form] at he
  have hl (k) : ∑ i, conj (liftData A k i) * (x i : ℂ) = (response A x k:ℂ) := by
    simp [response,liftData]
  simpa only [hl,LDL.energy,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    dotProduct, ← sq] using he

theorem bottom_error (c : Scalars P s γ K L) (v w : ℝ) :
    |(bottomRoot P*w+SpectralSampler.cross P*v)^2 - alpha P*v^2 -
      (pre P*w^2-variance P.gadgetStd*(v+w)^2)| ≤ 2*L*(v^2+w^2) := by
  let g := variance P.gadgetStd
  let a := SpectralSampler.cross P
  let r := bottomRoot P
  change |(r*w+a*v)^2 - alpha P*v^2 - (pre P*w^2-g*(v+w)^2)| ≤ _
  rw [show (r*w+a*v)^2 - alpha P*v^2 - (pre P*w^2-g*(v+w)^2) =
    (a^2-alpha P+g)*v^2+(r^2-pre P+g)*w^2+(r*a+g)*(2*v*w) by ring]
  have hx : |2*v*w| ≤ v^2+w^2 := abs_le.mpr ⟨by linarith [sq_nonneg (v+w)],
    by linarith [sq_nonneg (v-w)]⟩
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v), abs_of_nonneg (sq_nonneg w)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right c.g (sq_nonneg v))
    (mul_le_mul_of_nonneg_right c.root (sq_nonneg w)))
    (mul_le_mul c.product hx (abs_nonneg _) c.lp)).trans ?_
  exact le_of_eq (by ring)

def localCost (s K L : ℝ) := K + 2*L*(1+s^2)

theorem block_error (c : Scalars P s γ K L) (h : LDL.SpectralBound (liftData A) s)
    (x : Top p) (y : Bot p) :
    |upperPart P A x ⬝ᵥ upperPart P A x + lowerPart P A x y ⬝ᵥ lowerPart P A x y -
     (pre P*(x ⬝ᵥ x + y ⬝ᵥ y) - variance P.gadgetStd *
       ((response A x + y) ⬝ᵥ (response A x + y)))| ≤ localCost s K L*(x ⬝ᵥ x+y ⬝ᵥ y) := by
  let v := response A x
  let z := lowerPart P A x y
  let u := upperPart P A x
  let g := variance P.gadgetStd
  have h₁ : |z ⬝ᵥ z - alpha P*(v ⬝ᵥ v) -
      (pre P*(y ⬝ᵥ y) - g*((v+y) ⬝ᵥ (v+y)))| ≤ 2*L*(v ⬝ᵥ v + y ⬝ᵥ y) := by
    simp only [dotProduct, ← sq,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
      Pi.add_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => bottom_error c (v k) (y k))
  have h₂ : |(base P-pre P)*(x ⬝ᵥ x)| ≤ L*(x ⬝ᵥ x) := by
    rw [abs_mul,abs_of_nonneg (dot_nonneg _)]
    exact mul_le_mul_of_nonneg_right c.b (dot_nonneg _)
  have h₃ : v ⬝ᵥ v ≤ s^2*(x ⬝ᵥ x) := by simpa [v,dotProduct,sq] using response_bound h x
  have h₄ := top_error c h x
  change |u ⬝ᵥ u - (base P * (x ⬝ᵥ x) - alpha P * (v ⬝ᵥ v))| ≤ _ at h₄
  change |u ⬝ᵥ u + z ⬝ᵥ z - (pre P*(x ⬝ᵥ x + y ⬝ᵥ y) - g * ((v+y) ⬝ᵥ (v+y)))| ≤ _
  unfold localCost
  rw [abs_le] at h₁ h₂ h₄ ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₃ c.lp,
    mul_nonneg c.lp (dot_nonneg x), mul_nonneg c.kp (dot_nonneg y),
    mul_nonneg (mul_nonneg c.lp (sq_nonneg s)) (dot_nonneg y)]

end
end AdvancedEncryption.ExpLUT.Practical.Source

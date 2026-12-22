import PE.ExpLUT.Practical.StrictChecks

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {Q R : Matrix ι ι ℝ} {N : ℕ} {u : Accuracy}
variable {V : ι → ι → ℝ} {D : ℝ}

structure Ortho (V : ι → ι → ℝ) : Prop where
  unit : ∀ i, V i ⬝ᵥ V i = 1
  sum : ∀ x, ∑ i, (V i ⬝ᵥ x)^2 = x ⬝ᵥ x

def Axes (Q R : Matrix ι ι ℝ) (V : ι → ι → ℝ) :=
  ∀ i, (Q-R) *ᵥ V i = (quad Q (V i)-quad R (V i)) • V i

theorem axes [DecidableEq ι] (hp : Q.PosDef) (hr : R.PosDef) :
    ∃ V, Ortho V ∧ Axes Q R V := by
  have h : (Q-R).IsHermitian := hp.isHermitian.sub hr.isHermitian
  let U := h.eigenvectorUnitary
  let B := U.val
  have h₁ : Bᵀ * B = 1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Matrix.UnitaryGroup.star_mul_self U
  have h₂ : B * Bᵀ = 1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      U.property.2
  have hu (i) : Bᵀ i ⬝ᵥ Bᵀ i = 1 := by
    change (Bᵀ * B) i i = 1
    rw [h₁,one_apply_eq]
  refine ⟨Bᵀ,⟨hu,fun x => ?_⟩,fun i => ?_⟩
  · change ∑ i, (Bᵀ.mulVec x i)^2 = _
    simp only [sq]
    change Bᵀ *ᵥ x ⬝ᵥ Bᵀ *ᵥ x = _
    rw [dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,h₂,one_mulVec]
  · have he : (Q-R) *ᵥ Bᵀ i = h.eigenvalues i • Bᵀ i := by
      rw [show Bᵀ i = (h.eigenvectorBasis i).ofLp by
        funext j;exact h.eigenvectorUnitary_apply j i]
      exact h.mulVec_eigenvectorBasis _
    have hh := congrArg (fun x => Bᵀ i ⬝ᵥ x) he
    simp only [sub_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,hu,mul_one] at hh
    unfold quad
    rw [he,hh]

theorem Axes.symm (a : Axes Q R V) : Axes R Q V := by
  intro i
  rw [← neg_sub Q R,neg_mulVec,a,← neg_sub,neg_smul,neg_neg]

def diff (Q R : Matrix ι ι ℝ) (N : ℕ) (v : ι → ℝ) :=
  (quad Q v - quad R v) / (N:ℝ)^2

def Frobenius (Q R : Matrix ι ι ℝ) (N : ℕ) (D : ℝ) : Prop :=
  ∀ V : ι → ι → ℝ, Ortho V → ∑ i, (quad Q (V i) - quad R (V i))^2 ≤ (N:ℝ)^4*D

theorem Frobenius.sum (h : Frobenius Q R N D) (v : Ortho V) (hn : 1000 ≤ (N:ℝ)^2) :
    ∑ i, diff Q R N (V i)^2 ≤ D := by
  simp only [diff,div_pow,← Finset.sum_div,← pow_mul]
  rw [div_le_iff₀ (by exact pow_pos (by nlinarith [Nat.cast_nonneg (α:=ℝ) N]) 4),mul_comm]
  exact h V v

theorem Frobenius.symm (h : Frobenius Q R N D) : Frobenius R Q N D := by
  intro V v
  exact (Finset.sum_congr rfl fun i _ => (sub_sq_comm _ _)).trans_le (h V v)

theorem axes_energy (v : Ortho V) (a : Axes Q R V) (hp : Q.PosDef) (hr : R.PosDef)
    (x : ι → ℝ) :
    ((Q-R) *ᵥ x) ⬝ᵥ ((Q-R) *ᵥ x) =
      ∑ i, ((quad Q (V i)-quad R (V i))*(V i ⬝ᵥ x))^2 := by
  rw [← v.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : V i ⬝ᵥ (Q-R) *ᵥ x = x ⬝ᵥ (Q-R) *ᵥ V i := by
    simp only [sub_mulVec,dotProduct_sub,adjoint hp (V i) x,adjoint hr (V i) x]
  rw [he,a,dotProduct_smul,smul_eq_mul,dotProduct_comm x]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

import PE.ExpLUT.Practical.StrictChecks

namespace AdvancedEncryption.ExpLUT.Practical.Source.Marginal
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {ι : Type} [Fintype ι] {p : Params}

def update (A : Matrix ι ι ℝ) (v : ι → ℝ) (D : ℝ) :=
  A + D⁻¹ • vecMulVec v v

theorem update_quad (A : Matrix ι ι ℝ) (v x : ι → ℝ) (D : ℝ) :
    quad (update A v D) x = quad A x + (v ⬝ᵥ x)^2 / D := by
  rw [quad, update, add_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, quad, dotProduct_comm x v]
  change _ + D⁻¹ * ((v ⬝ᵥ x) * (v ⬝ᵥ x)) = _
  rw [sq, div_eq_inv_mul]

omit [Fintype ι] in
theorem update_wide {A : Matrix ι ι ℝ} {v : ι → ℝ} {D : ℝ}
    (ha : ∀ i, 0 < A i i ∧ A i i ≤ 1/16)
    (hd : 0 < D) (hv : ∀ i, 64*(v i)^2 ≤ D) : Wide (update A v D) := by
  intro i
  simp only [update, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ← sq,
    ← div_eq_inv_mul]
  exact ⟨add_pos_of_pos_of_nonneg (ha i).1 (by positivity), by
    have h : (v i)^2/D ≤ 1/64 := (div_le_iff₀ hd).mpr (by linarith [hv i])
    linarith [(ha i).2,Real.pi_gt_three]⟩

/-- Complete the square after adding a scalar observation. Only the single
linear system for the response w is needed. -/
theorem rank_square {A : Matrix ι ι ℝ} (hp : A.PosDef) {v w : ι → ℝ} (hw : A *ᵥ w = v)
    {D : ℝ} (hd : 0 < D) (x a : ι → ℝ) (y : ℝ) :
    quad A (x-a) + (y - v ⬝ᵥ x)^2/D =
      (y - v ⬝ᵥ a)^2/(D + v ⬝ᵥ w) + quad (update A v D)
        (x - (a + ((y - v ⬝ᵥ a)/(D + v ⬝ᵥ w)) • w)) := by
  have hn : 0 ≤ v ⬝ᵥ w := by rw [dotProduct_comm,← hw]; exact nonneg_quad hp w
  have hd' := add_pos_of_pos_of_nonneg hd hn
  have e (t : ℝ) : quad A (x-a-t • w) =
      quad A (x-a) - 2*t*(v ⬝ᵥ (x-a)) + t^2*(v ⬝ᵥ w) := by
    rw [quad, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      adjoint hp w (x-a), hw, dotProduct_comm (x-a) v, dotProduct_comm w v, quad]
    simp only [smul_eq_mul]
    ring
  rw [← sub_sub, update_quad, e, dotProduct_sub, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

end
end AdvancedEncryption.ExpLUT.Practical.Source.Marginal

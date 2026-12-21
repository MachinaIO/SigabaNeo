import PE.ExpLUT.Practical.Convolution.Smoothing

/-! Completion of the square for covariance bI - g A Aᵀ. -/
namespace AdvancedEncryption.ExpLUT.Practical.Convolution
open Matrix SigabaNeo.Lattices
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [DecidableEq κ]
def cov (A : Matrix ι κ ℝ) (b g : ℝ) :=
  b • (1 : Matrix ι ι ℝ) - g • (A * Aᵀ)

def precZ (A : Matrix ι κ ℝ) (b g : ℝ) :=
  g⁻¹ • (1 : Matrix κ κ ℝ) + Aᵀ * (cov A b g)⁻¹ * A

def shiftZ (A : Matrix ι κ ℝ) (b g : ℝ) (x : ι → ℝ) :=
  (g/b) • (Aᵀ *ᵥ x)

variable {A : Matrix ι κ ℝ} {b g : ℝ}

theorem precZ_quad (A : Matrix ι κ ℝ) (b g : ℝ) (t : κ → ℝ) :
    quad (precZ A b g) t = t ⬝ᵥ t / g + quad (cov A b g)⁻¹ (A *ᵥ t) := by
  rw [quad, precZ, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t Aᵀ, vecMul_transpose,
    quad, div_eq_inv_mul]

theorem square (hb : 0 < b) (hg : 0 < g) (hQ : (cov A b g).PosDef)
    (x : ι → ℝ) (z : κ → ℝ) :
    quad (cov A b g)⁻¹ (x - A *ᵥ z) + z ⬝ᵥ z / g =
      x ⬝ᵥ x / b + quad (precZ A b g) (z - shiftZ A b g x) := by
  let Q := cov A b g
  let μ := shiftZ A b g x
  let v := x - A *ᵥ μ
  have hv : Q⁻¹ *ᵥ v = b⁻¹ • x := by
    have he : v = Q *ᵥ (b⁻¹ • x) := by
      unfold v μ shiftZ Q cov
      rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hb.ne',
        one_smul, mulVec_smul, mulVec_smul, smul_smul, ← mulVec_mulVec, div_eq_mul_inv]
    rw [he, mulVec_mulVec, nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp hQ.isUnit), one_mulVec]
  have hl (y : ι → ℝ) : v ⬝ᵥ Q⁻¹ *ᵥ y = b⁻¹ * (x ⬝ᵥ y) := by
    have hs : (Q⁻¹)ᵀ = Q⁻¹ := by simpa using hQ.inv.isHermitian.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, hv, smul_dotProduct, smul_eq_mul]
  have hm (y : κ → ℝ) : μ ⬝ᵥ y = (g/b) * (x ⬝ᵥ A *ᵥ y) := by
    rw [show μ = (g/b) • (Aᵀ *ᵥ x) from rfl, smul_dotProduct, smul_eq_mul,
      dotProduct_mulVec, mulVec_transpose]
  suffices aux : ∀ t : κ → ℝ, quad Q⁻¹ (v - A *ᵥ t) + (μ+t) ⬝ᵥ (μ+t) / g =
      x ⬝ᵥ x / b + quad (precZ A b g) t by
    have h := aux (z-μ)
    rw [add_sub_cancel, show v - A *ᵥ (z-μ) = x - A *ᵥ z by
      unfold v; rw [mulVec_sub]; abel] at h
    exact h
  intro t
  rw [precZ_quad, quad, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hl, hl,
    hv, dotProduct_smul, smul_eq_mul, dotProduct_comm (A *ᵥ t) x, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_comm t μ, hm, hm,
    show x ⬝ᵥ v = x ⬝ᵥ x - x ⬝ᵥ A *ᵥ μ from dotProduct_sub _ _ _, quad]
  unfold Q
  field_simp
  ring

omit [DecidableEq ι] in
theorem nonneg_quad {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (x : ι → ℝ) : 0 ≤ quad Q x := by
  simpa [quad] using hQ.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq ι] in
theorem dot_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq κ] in
theorem dominate (hb : 0 < b) (hg : 0 < g) (hQ : (cov A b g).PosDef) (x : ι → ℝ) :
    x ⬝ᵥ x / b ≤ quad (cov A b g)⁻¹ x := by
  classical
  have h := square hb hg hQ x 0
  rw [mulVec_zero, sub_zero, zero_dotProduct, zero_div, add_zero, precZ_quad] at h
  rw [h]
  exact le_add_of_nonneg_right (add_nonneg (div_nonneg (dot_nonneg _) hg.le)
    (nonneg_quad hQ.inv _))

end
end AdvancedEncryption.ExpLUT.Practical.Convolution

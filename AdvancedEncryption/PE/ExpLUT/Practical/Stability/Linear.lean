import PE.ExpLUT.Practical.Stability.Rounding

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Complete the square in the integer seed. C is the linear map per integer
seed unit, for instance B / 2^48. d and v are seed and rounding variances. -/
structure Accuracy where
  c : ℝ
  d : ℝ
  lo : 1/2^48 ≤ c
  hi : c ≤ 1
  nonneg : 0 ≤ d
  bounded : d ≤ 1/2

def strict : Accuracy := ⟨1/2^48, 1/2^80, le_rfl, by norm_num, by norm_num, by norm_num⟩

theorem positive (a : Accuracy) : 0 < a.c := lt_of_lt_of_le (by norm_num) a.lo

variable [DecidableEq ι] [DecidableEq κ]

def shape (C : Matrix ι κ ℝ) (v d : ℝ) :=
  v • (1 : Matrix ι ι ℝ) + d • (C * Cᵀ)

def precision (C : Matrix ι κ ℝ) (v d : ℝ) :=
  d⁻¹ • (1 : Matrix κ κ ℝ) + v⁻¹ • (Cᵀ * C)

def offset (C : Matrix ι κ ℝ) (v d : ℝ) (x : ι → ℝ) :=
  d • (Cᵀ *ᵥ (shape C v d)⁻¹ *ᵥ x)

variable {C : Matrix ι κ ℝ} {v d : ℝ}

omit [DecidableEq κ] in
theorem shape_quad (C : Matrix ι κ ℝ) (v d : ℝ) (y : ι → ℝ) :
    quad (shape C v d) y = v * (y ⬝ᵥ y) + d * ((Cᵀ *ᵥ y) ⬝ᵥ (Cᵀ *ᵥ y)) := by
  rw [quad, shape, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rfl

omit [DecidableEq κ] in
theorem shape_pos (C : Matrix ι κ ℝ) (hv : 0 < v) (hd : 0 < d) : (shape C v d).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · change (shape C v d)ᴴ = _
    simp [shape]
  · intro x hx
    have hp : 0 < x ⬝ᵥ x := by
      simpa using (Matrix.PosDef.one (n := ι) (R := ℝ)).dotProduct_mulVec_pos hx
    rw [show star x = x by simp, ← quad, shape_quad]
    exact add_pos_of_pos_of_nonneg (mul_pos hv hp) (mul_nonneg hd.le (dot_nonneg _))

omit [DecidableEq ι] in
theorem precision_quad (C : Matrix ι κ ℝ) (v d : ℝ) (t : κ → ℝ) :
    quad (precision C v d) t = (t ⬝ᵥ t)/d + ((C *ᵥ t) ⬝ᵥ (C *ᵥ t))/v := by
  rw [quad, precision, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    div_eq_inv_mul, div_eq_inv_mul]
  rfl

theorem complete (hv : 0 < v) (hd : 0 < d) (C : Matrix ι κ ℝ) (x : ι → ℝ) (z : κ → ℝ) :
    z ⬝ᵥ z / d + ((x - C *ᵥ z) ⬝ᵥ (x - C *ᵥ z)) / v =
      quad (shape C v d)⁻¹ x + quad (precision C v d) (z - offset C v d x) := by
  let y := (shape C v d)⁻¹ *ᵥ x
  let μ := offset C v d x
  have he : x = v • y + C *ᵥ μ := by
    have e : shape C v d *ᵥ y = x := by
      unfold y
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
        (shape_pos C hv hd).isUnit), one_mulVec]
    rw [shape, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at e
    unfold μ offset
    rw [mulVec_smul]
    exact e.symm
  have hm (t : κ → ℝ) : μ ⬝ᵥ t = d * (y ⬝ᵥ C *ᵥ t) := by
    unfold μ offset
    rw [smul_dotProduct, smul_eq_mul, mulVec_transpose, dotProduct_mulVec]
  have hq : quad (shape C v d)⁻¹ x = v * (y ⬝ᵥ y) + (y ⬝ᵥ C *ᵥ μ) := by
    change x ⬝ᵥ y = _
    rw [he, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (C *ᵥ μ)]
  suffices aux : ∀ t : κ → ℝ, (μ+t) ⬝ᵥ (μ+t) / d +
      ((v • y - C *ᵥ t) ⬝ᵥ (v • y - C *ᵥ t)) / v =
      quad (shape C v d)⁻¹ x + quad (precision C v d) t by
    have h := aux (z-μ)
    rw [add_sub_cancel, show v • y - C *ᵥ (z-μ) = x - C *ᵥ z by
      rw [he, mulVec_sub]; abel] at h
    exact h
  intro t
  rw [precision_quad, hq]
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm t μ, dotProduct_comm (C *ᵥ t) y, hm]
  field_simp
  ring

omit [DecidableEq ι] in
theorem unit_quad {H : Matrix κ κ ℝ} (j : κ) : quad H (Pi.single j 1) = H j j := by
  rw [quad, dotProduct_comm, dotProduct_single, mul_one]
  exact (dotProduct_single _ _ _).trans (mul_one _)

end
end AdvancedEncryption.ExpLUT.Practical.Stability

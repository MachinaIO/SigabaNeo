import SigabaNeoStd.Lattices.Trapdoor.MP12.Quadratic

/-!
# Perturbation and completion of the square

Write X for the vertical concatenation of the short matrix and the identity.
Only the smaller Gram matrix XᵀX occurs in the correction to the spherical
proposal. The same inverse determines the Gaussian left after marginalizing
the gadget sample.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open Matrix
open scoped ENNReal Matrix
noncomputable section

variable {ℓ : ℕ}

variable {m k : ℕ}

theorem sq_dot (x : RV k) : sq x = x ⬝ᵥ x := by simp [sq, dotProduct, pow_two]

theorem adjoint_dot (X : Matrix (Fin m) (Fin k) ℝ) (v : RV k) (w : RV m) :
    v ⬝ᵥ Xᵀ *ᵥ w = (X *ᵥ v) ⬝ᵥ w := by rw [dotProduct_mulVec, vecMul_transpose]

/-- A quantitative gap, including both scalar width requirements. -/
structure Gap (X : Matrix (Fin m) (Fin k) ℝ) (s g : ℝ) : Prop where
  width : 16 ≤ s
  gadget : 16 ≤ g
  bound : ∀ v, 2*g^2*sq (X *ᵥ v) ≤ s^2*sq v

variable (X : Matrix (Fin m) (Fin k) ℝ) (s g : ℝ)

def complement := 1 - (g^2 / s^2) • (Xᵀ * X)

def precision : QuadraticForm ℝ (RV k) :=
  (1/g^2) • (toBilin' (complement X s g)⁻¹).toQuadraticMap

def correction (p : RV m) : ℝ :=
  g^2/s^4 * ((Xᵀ *ᵥ p) ⬝ᵥ (complement X s g)⁻¹ *ᵥ (Xᵀ *ᵥ p))

def cost (p : RV m) : ℝ := sq p / s^2 + correction X s g p

def shift (x : RV m) := (g^2/s^2) • (Xᵀ *ᵥ x)

theorem complement_apply (z : RV k) :
    complement X s g *ᵥ z = z - (g^2 / s^2) • (Xᵀ *ᵥ (X *ᵥ z)) := by
  rw [complement, sub_mulVec, one_mulVec, smul_mulVec, mulVec_mulVec]

theorem precision_apply (z : RV k) :
    precision X s g z = (z ⬝ᵥ (complement X s g)⁻¹ *ᵥ z) / g^2 := by
  simp [precision, LinearMap.BilinMap.toQuadraticMap_apply, toBilin'_apply', div_eq_mul_inv,
    mul_comm]

theorem complement_dot (z y : RV k) :
    (complement X s g *ᵥ z) ⬝ᵥ y =
      z ⬝ᵥ y - (g^2/s^2)*((X *ᵥ z) ⬝ᵥ X *ᵥ y) := by
  rw [dotProduct_comm, complement_apply, dotProduct_sub, dotProduct_smul, adjoint_dot,
    smul_eq_mul, dotProduct_comm y, dotProduct_comm (X *ᵥ y)]

theorem complement_symm (z y : RV k) :
    (complement X s g *ᵥ z) ⬝ᵥ y = z ⬝ᵥ (complement X s g *ᵥ y) := by
  rw [complement_dot, dotProduct_comm z (complement X s g *ᵥ y), complement_dot, dotProduct_comm y,
    dotProduct_comm (X *ᵥ y)]

variable {X s g}
namespace Gap

theorem s_pos (h : Gap X s g) : 0 < s := by linarith [h.width]
theorem g_pos (h : Gap X s g) : 0 < g := by linarith [h.gadget]

theorem lower_complement (h : Gap X s g) (z : RV k) :
    sq z / 2 ≤ (complement X s g *ᵥ z) ⬝ᵥ z := by
  rw [complement_dot, ← sq_dot, ← sq_dot]
  have hs := h.s_pos
  field_simp
  linarith [h.bound z]

theorem unit_det (h : Gap X s g) : IsUnit (complement X s g).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro a b e
  by_contra hn
  have v := h.lower_complement (a-b)
  rw [mulVec_sub, e, sub_self, zero_dotProduct] at v
  linarith [sq_pos' (sub_ne_zero.mpr hn)]

theorem inverse_apply (h : Gap X s g) (z : RV k) :
    complement X s g *ᵥ ((complement X s g)⁻¹ *ᵥ z) = z := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ h.unit_det, one_mulVec]

theorem inverse_lower (h : Gap X s g) (z : RV k) :
    sq ((complement X s g)⁻¹ *ᵥ z) / 2 ≤ z ⬝ᵥ ((complement X s g)⁻¹ *ᵥ z) := by
  have hl := h.lower_complement ((complement X s g)⁻¹ *ᵥ z)
  rwa [h.inverse_apply] at hl

theorem inverse_upper (h : Gap X s g) (z : RV k) :
    z ⬝ᵥ ((complement X s g)⁻¹ *ᵥ z) ≤ 2 * sq z := by
  let v := (complement X s g)⁻¹ *ᵥ z
  have hp := sq_nonneg' (v - (2:ℝ) • z)
  rw [sq_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm v z, ← sq_dot, ← sq_dot] at hp
  linarith [show sq v / 2 ≤ z ⬝ᵥ v from h.inverse_lower z]

theorem correction_nonneg (h : Gap X s g) (p : RV m) : 0 ≤ correction X s g p := by
  apply mul_nonneg (by positivity)
  exact le_trans (div_nonneg (sq_nonneg' _) (by norm_num)) (h.inverse_lower _)

theorem precision_pos (h : Gap X s g) (z : RV k) (hz : z ≠ 0) :
    0 < precision X s g z := by
  rw [precision_apply]
  apply div_pos _ (pow_pos h.g_pos 2)
  apply lt_of_lt_of_le _ (h.inverse_lower z)
  apply half_pos
  apply sq_pos'
  intro he
  have h' := h.inverse_apply z
  rw [he, mulVec_zero] at h'
  exact hz h'.symm

theorem precision_upper (h : Gap X s g) (hw : 16 * amp ℓ ≤ g) (z : RV k) :
    floorWidth ℓ ^ 2 * precision X s g z ≤ sq z := by
  rw [precision_apply, ← mul_div_assoc, div_le_iff₀ (pow_pos h.g_pos 2)]
  have hg : 2 * floorWidth ℓ ^ 2 ≤ g^2 := by
    unfold floorWidth
    nlinarith [amp_pos ℓ, sq_nonneg (amp ℓ)]
  linarith [mul_le_mul_of_nonneg_left (h.inverse_upper z) (sq_nonneg (floorWidth ℓ)),
    mul_le_mul_of_nonneg_left hg (sq_nonneg' z)]

theorem normalizer (h : Gap X s g) (hw : 16 * amp ℓ ≤ g) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ v, Band ℓ k c (mass (precision X s g) v) :=
  mass_band _ h.precision_pos (h.precision_upper hw)

/-- The correction exactly accounts for the correlation of Xz. -/
theorem complete (h : Gap X s g) (p : RV m) (z : RV k) :
    cost X s g p + sq z / g^2 =
      sq (p + X *ᵥ z) / s^2 + precision X s g (z - shift X s g (p + X *ᵥ z)) := by
  let C := complement X s g
  let y := Xᵀ *ᵥ p
  let b := g^2/s^2
  have e : z - shift X s g (p + X *ᵥ z) = C *ᵥ z - b • y := by
    rw [shift, mulVec_add, smul_add]
    unfold C b y
    rw [complement_apply]
    abel
  have i : C⁻¹ *ᵥ (C *ᵥ z - b • y) = z - b • (C⁻¹ *ᵥ y) := by
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _ h.unit_det, one_mulVec]
  have a : (C *ᵥ z) ⬝ᵥ (C⁻¹ *ᵥ y) = z ⬝ᵥ y := by
    unfold C
    rw [complement_symm, h.inverse_apply]
  have w : (C *ᵥ z) ⬝ᵥ z = sq z - b * sq (X *ᵥ z) := by
    rw [sq_dot, sq_dot, ← complement_dot]
  have j : z ⬝ᵥ y = X *ᵥ z ⬝ᵥ p := adjoint_dot _ _ _
  rw [e, precision_apply, i, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, w, a, dotProduct_comm y z, j]
  rw [sq_dot (p + _), add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm p (X *ᵥ z), ← sq_dot, ← sq_dot]
  unfold b C y cost correction
  have hs := h.s_pos
  have hg := h.g_pos
  field_simp
  ring

end Gap
end
end SigabaNeo.Lattices.Trapdoor.MP12

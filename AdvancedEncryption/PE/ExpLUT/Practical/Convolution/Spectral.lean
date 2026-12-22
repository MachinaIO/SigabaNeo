import PE.ExpLUT.Practical.Convolution.Square

/-! An inverse-free sufficient condition on the real lifted operator. -/
namespace AdvancedEncryption.ExpLUT.Practical.Convolution
open Matrix SigabaNeo.Lattices
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ} {b g : ℝ}

/-- Equivalently, the squared operator norm of A is at most b/(2g)
for positive g. This is a sufficient condition, not a necessary one. -/
def Spectral (A : Matrix ι κ ℝ) (b g : ℝ) : Prop :=
  ∀ y : ι → ℝ, 2 * g * ((Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y)) ≤ b * (y ⬝ᵥ y)

omit [DecidableEq κ] in
theorem cov_quad (A : Matrix ι κ ℝ) (b g : ℝ) (y : ι → ℝ) :
    quad (cov A b g) y = b * (y ⬝ᵥ y) - g * ((Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y)) := by
  rw [quad, cov, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rfl

omit [DecidableEq κ] in
theorem spectral_pos (hb : 0 < b) (h : Spectral A b g) : (cov A b g).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · change (cov A b g)ᴴ = cov A b g
    simp [cov]
  · intro y hy
    have hp : 0 < y ⬝ᵥ y := by
      simpa using (Matrix.PosDef.one (n := ι) (R := ℝ)).dotProduct_mulVec_pos hy
    rw [show star y = y by simp, ← quad, cov_quad]
    linarith [h y, mul_pos hb hp]

theorem spectral_wide (hb : 0 < b) (hg : 0 < g) (hu : 64 ≤ Real.pi*g)
    (h : Spectral A b g) : Wide (precZ A b g) := by
  have hQ := spectral_pos hb h
  intro j
  let t : κ → ℝ := Pi.single j 1
  let y := (cov A b g)⁻¹ *ᵥ A *ᵥ t
  have hy : cov A b g *ᵥ y = A *ᵥ t := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ.isUnit), one_mulVec]
  have e : quad (cov A b g)⁻¹ (A *ᵥ t) = quad (cov A b g) y := by
    symm; rw [quad, hy, dotProduct_comm]
    rfl
  have he : quad (cov A b g) y = (Aᵀ *ᵥ y) ⬝ᵥ t := by
    rw [quad, hy, dotProduct_mulVec, mulVec_transpose]
  have ht : t ⬝ᵥ t = 1 := by simp [t, dotProduct_single]
  have ht' : quad (precZ A b g) t = precZ A b g j j := by
    rw [quad, dotProduct_comm, show t = Pi.single j (1:ℝ) from rfl, dotProduct_single, mul_one]
    exact (dotProduct_single _ _ _).trans (mul_one _)
  rw [← ht', precZ_quad, ht]
  constructor
  · exact add_pos_of_pos_of_nonneg (by positivity) (nonneg_quad hQ.inv _)
  · rw [e]
    have hn := dot_nonneg (t - g • (Aᵀ *ᵥ y))
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, ht, dotProduct_comm t (Aᵀ *ᵥ y), ← he] at hn
    have hl : g * ((Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y)) ≤ quad (cov A b g) y := by
      rw [cov_quad]; linarith [h y]
    have hle : quad (cov A b g) y ≤ 1/g := by
      rw [le_div_iff₀ hg]; linarith [mul_le_mul_of_nonneg_left hl hg.le]
    refine (add_le_add le_rfl hle).trans ?_
    rw [← add_div, div_le_div_iff₀ hg (by norm_num)]
    linarith

end
end AdvancedEncryption.ExpLUT.Practical.Convolution

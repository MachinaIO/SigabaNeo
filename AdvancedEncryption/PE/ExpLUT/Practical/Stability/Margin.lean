import PE.ExpLUT.Practical.Stability.Quadratic

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Relax the spectral margin to g A Aᵀ ≤ (63/64)b I. -/

def Margin (A : Matrix ι κ ℝ) (b g : ℝ) : Prop :=
  ∀ y : ι → ℝ, 64 * g * ((Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y)) ≤ 63 * b * (y ⬝ᵥ y)

variable [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ} {b g : ℝ}

omit [DecidableEq κ] in
theorem margin_lower (h : Margin A b g) (y : ι → ℝ) :
    b/64 * (y ⬝ᵥ y) ≤ quad (cov A b g) y := by
  rw [cov_quad]; linarith [h y]

omit [DecidableEq κ] in
theorem margin_pos (hb : 0 < b) (h : Margin A b g) : (cov A b g).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · change (cov A b g)ᴴ = _
    simp [cov]
  · intro y hy
    have hp : 0 < y ⬝ᵥ y := by
      simpa using (Matrix.PosDef.one (n := ι) (R := ℝ)).dotProduct_mulVec_pos hy
    rw [show star y = y by simp, ← quad]
    exact lt_of_lt_of_le (by positivity) (margin_lower h y)

theorem margin_wide (hb : 0 < b) (hg : 0 < g) (hu : 2048 ≤ Real.pi*g)
    (h : Margin A b g) : Wide (precZ A b g) := by
  have hQ := margin_pos hb h
  intro j
  let t : κ → ℝ := Pi.single j 1
  let y := (cov A b g)⁻¹ *ᵥ A *ᵥ t
  have hy : cov A b g *ᵥ y = A *ᵥ t := inv_apply hQ _
  have e : quad (cov A b g)⁻¹ (A *ᵥ t) = quad (cov A b g) y := by
    symm; rw [quad, hy, dotProduct_comm]; rfl
  have he : quad (cov A b g) y = (Aᵀ *ᵥ y) ⬝ᵥ t := by
    rw [quad, hy, dotProduct_mulVec, mulVec_transpose]
  have ht : t ⬝ᵥ t = 1 := by simp [t, dotProduct_single]
  rw [← unit_quad (H := precZ A b g) j, precZ_quad, ht]
  constructor
  · exact add_pos_of_pos_of_nonneg (by positivity) (nonneg_quad hQ.inv _)
  · change 1/g + quad (cov A b g)⁻¹ (A *ᵥ t) ≤ _
    rw [e]
    have hn := dot_nonneg ((63:ℝ) • t - g • (Aᵀ *ᵥ y))
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, ht, dotProduct_comm t (Aᵀ *ᵥ y), ← he] at hn
    have hl : g * ((Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y)) ≤ 63 * quad (cov A b g) y := by
      rw [cov_quad]; linarith [h y]
    have hle : quad (cov A b g) y ≤ 63/g := by
      rw [le_div_iff₀ hg]; linarith [mul_le_mul_of_nonneg_left hl hg.le]
    refine (add_le_add le_rfl hle).trans ?_
    rw [← add_div, div_le_div_iff₀ hg (by norm_num)]
    linarith

variable {u : Accuracy} {Q D : Matrix ι ι ℝ} {N : ℕ}

omit [DecidableEq ι] in
theorem floors (hb : 128 * (N:ℝ)^2 ≤ b) (h : ∀ y, b/64 * (y ⬝ᵥ y) ≤ quad Q y)
    (he : Nearby u D Q N) : Floor D N ∧ Floor Q N := by
  have lo (y : ι → ℝ) : 2 * (N:ℝ)^2 * (y ⬝ᵥ y) ≤ quad Q y := by
    exact (mul_le_mul_of_nonneg_right (by linarith) (dot_nonneg y)).trans (h y)
  constructor <;> intro y <;>
    linarith [lo y, (abs_le.mp (he y)).1, mul_le_mul_of_nonneg_right u.bounded (mul_nonneg (sq_nonneg (N:ℝ)) (dot_nonneg y)),
      mul_nonneg (sq_nonneg (N:ℝ)) (dot_nonneg y)]

omit [DecidableEq κ] in
theorem upper {s : ℚ} (hb : 128 * (N:ℝ)^2 ≤ variance s) (hg : 0 < g)
    (he : Nearby u D (cov A (variance s) g) N) (y : ι → ℝ) :
    quad D y ≤ variance (2*s) * (y ⬝ᵥ y) := by
  have ht := (abs_le.mp (he y)).2
  rw [cov_quad] at ht
  rw [show variance (2*s) = 4 * variance s by unfold variance; push_cast; ring]
  linarith [mul_le_mul_of_nonneg_right hb (dot_nonneg y), mul_nonneg hg.le (dot_nonneg (Aᵀ *ᵥ y)),
    mul_le_mul_of_nonneg_right u.bounded (mul_nonneg (sq_nonneg (N:ℝ)) (dot_nonneg y)),
      mul_nonneg (sq_nonneg (N:ℝ)) (dot_nonneg y)]

theorem seed_wide {C : Matrix ι κ ℝ} {v d u : ℝ}
    (hv : 16 ≤ v) (hd : 64 ≤ d) (hs : u ≤ d/4)
    (hu : ∀ y, quad (shape C v d) y ≤ u * (y ⬝ᵥ y)) : Wide (precision C v d) := by
  intro j
  let t : κ → ℝ := Pi.single j 1
  let y := C *ᵥ t
  let w := Cᵀ *ᵥ y
  have ht : t ⬝ᵥ t = 1 := by simp [t, dotProduct_single]
  have he : w ⬝ᵥ t = y ⬝ᵥ y := by unfold w; rw [mulVec_transpose, ← dotProduct_mulVec]
  have ha := hu y
  rw [shape_quad] at ha
  have hl : w ⬝ᵥ w ≤ (y ⬝ᵥ y)/4 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < d)
    unfold w
    linarith [mul_le_mul_of_nonneg_right hs (dot_nonneg y),
      mul_nonneg (by linarith : 0 ≤ v) (dot_nonneg y)]
  have hb := dot_nonneg (w - (1/4:ℝ) • t)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ht, dotProduct_comm t w, he] at hb
  rw [← unit_quad (H := precision C v d) j, precision_quad, ht]
  change 0 < 1/d + (y ⬝ᵥ y)/v ∧ 1/d + (y ⬝ᵥ y)/v ≤ _
  have hv' : 0 < v := by linarith
  have hd' : 0 < d := by linarith
  constructor
  · exact add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (dot_nonneg _) hv'.le)
  · have h₁ : 1/d ≤ 1/64 := by rw [div_le_iff₀ hd']; linarith
    have h₂ : (y ⬝ᵥ y)/v ≤ 1/64 := by rw [div_le_iff₀ hv']; linarith
    linarith [Real.pi_gt_three]

end
end AdvancedEncryption.ExpLUT.Practical.Stability

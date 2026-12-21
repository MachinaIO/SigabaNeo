import PE.ExpLUT.Practical.Stability.Linear

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Deterministic perturbation calculus. The constants use an integer shift
length N below the least standard deviation. -/

def Floor (Q : Matrix ι ι ℝ) (N : ℕ) : Prop :=
  ∀ y, (N:ℝ)^2 * (y ⬝ᵥ y) ≤ quad Q y

def Nearby (u : Accuracy) (Q R : Matrix ι ι ℝ) (N : ℕ) : Prop :=
  ∀ y, |quad Q y - quad R y| ≤ (N:ℝ)^2 * u.d * (y ⬝ᵥ y)

variable {u : Accuracy} {Q R : Matrix ι ι ℝ} {N : ℕ}

theorem Nearby.symm (h : Nearby u Q R N) : Nearby u R Q N := by
  intro y; rw [abs_sub_comm]; exact h y

theorem adjoint (hp : Q.PosDef) (x y : ι → ℝ) : x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
  have h : Qᵀ = Q := by simpa using hp.isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

variable [DecidableEq ι]

theorem inv_apply (hp : Q.PosDef) (x : ι → ℝ) : Q *ᵥ Q⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hp.isUnit), one_mulVec]

theorem variation (hp : Q.PosDef) (x y : ι → ℝ) :
    quad Q (y - Q⁻¹ *ᵥ x) = quad Q y - 2 * (x ⬝ᵥ y) + quad Q⁻¹ x := by
  rw [quad, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, adjoint hp (Q⁻¹ *ᵥ x) y,
    inv_apply hp, dotProduct_comm y x, dotProduct_comm (Q⁻¹ *ᵥ x) x, quad, quad]
  ring

theorem inverse_bound (hp : Q.PosDef) (hf : Floor Q N) (x : ι → ℝ) :
    (N:ℝ)^2 * quad Q⁻¹ x ≤ x ⬝ᵥ x := by
  let y := Q⁻¹ *ᵥ x
  have hl := hf y
  rw [quad, show Q *ᵥ y = x from inv_apply hp x, dotProduct_comm y x] at hl
  have hh := dot_nonneg (x - (N:ℝ)^2 • y)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm y x] at hh
  change (N:ℝ)^2 * (x ⬝ᵥ y) ≤ _
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (N:ℝ))]

theorem inverse_lower (hp : Q.PosDef) {b : ℝ} (hb : 0 < b)
    (hu : ∀ y, quad Q y ≤ b * (y ⬝ᵥ y)) (x : ι → ℝ) : x ⬝ᵥ x / b ≤ quad Q⁻¹ x := by
  have he := nonneg_quad hp (b⁻¹ • x - Q⁻¹ *ᵥ x)
  rw [variation hp] at he
  have hl : x ⬝ᵥ x / b = 2 * (x ⬝ᵥ (b⁻¹ • x)) - b * ((b⁻¹ • x) ⬝ᵥ (b⁻¹ • x)) := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
    ring
  rw [hl]
  linarith [hu (b⁻¹ • x)]

theorem finite_of_upper (hp : Q.PosDef) {s : ℚ} (hs : 0 < s)
    (hu : ∀ y, quad Q y ≤ variance s * (y ⬝ᵥ y)) : (∑' x, weight Q x) ≠ ∞ := by
  simpa [theta, weight] using (theta_zero_finite (H := Q⁻¹) hs
    (inverse_lower hp (variance_pos hs) hu))

theorem inverse_change (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N)
    (h : Nearby u Q R N) (x : ι → ℝ) :
    (quad R⁻¹ x - quad Q⁻¹ x)/2 ≤
      u.d * ∑ i, ((N:ℝ) * (Q⁻¹ *ᵥ x) i)^2 := by
  let a := Q⁻¹ *ᵥ x
  let b := R⁻¹ *ᵥ x
  have he := hf (b - Q⁻¹ *ᵥ x)
  rw [variation hp] at he
  have hq : quad R b = x ⬝ᵥ b := by
    rw [quad, show R *ᵥ b = x from inv_apply hr x, dotProduct_comm]
  have hn := (abs_le.mp (h b)).2
  rw [hq] at hn
  have hs : b ⬝ᵥ b ≤ 2 * (a ⬝ᵥ a) + 2 * ((b-a) ⬝ᵥ (b-a)) := by
    have h₂ := dot_nonneg (b - (2:ℝ) • a)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h₂ ⊢
    linarith
  have eq : (∑ i, ((N:ℝ) * (Q⁻¹ *ᵥ x) i)^2) = (N:ℝ)^2 * (a ⬝ᵥ a) := by
    simp only [mul_pow, ← Finset.mul_sum]
    simp only [sq, dotProduct, a]
  rw [eq]
  change (x ⬝ᵥ b - quad Q⁻¹ x)/2 ≤ _
  change (N:ℝ)^2 * ((b-a) ⬝ᵥ (b-a)) ≤ _ at he
  linarith only [he, hn,
    mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg (N:ℝ)) u.nonneg),
    mul_le_mul_of_nonneg_right u.bounded (mul_nonneg (sq_nonneg (N:ℝ)) (dot_nonneg (b-a)))]

end
end AdvancedEncryption.ExpLUT.Practical.Stability

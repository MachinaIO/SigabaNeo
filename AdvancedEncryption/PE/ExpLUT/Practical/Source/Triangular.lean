import PE.ExpLUT.Practical.Source.ComplexEnergy

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open scoped ComplexConjugate
variable {m n : ℕ}



structure Tri (A : CM n) (g b : ℝ) : Prop where
  pos : 0 < g
  upper : A.IsUpperTriangular
  diag : ∀ i, A i i = (‖A i i‖ : ℂ)
  lo : ∀ x, g*energy x ≤ energy (A *ᵥ x)
  hi : ∀ x, energy (A *ᵥ x) ≤ b*energy x

variable {A B : CM n} {g b δ : ℝ}

theorem Tri.unit (h : Tri A g b) : IsUnit A := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y e
  have ht := h.lo (x-y)
  rw [mulVec_sub,e,sub_self,show energy (0:CV n) = 0 by simp [energy]] at ht
  exact sub_eq_zero.mp (en_zero _ (nonpos_of_mul_nonpos_right ht h.pos))

theorem Tri.inverse (h : Tri A g b) : A⁻¹.IsUpperTriangular := by
  let := h.unit.invertible
  exact blockTriangular_inv_of_blockTriangular h.upper

theorem upper_diag (ha : A.IsUpperTriangular) (hb : B.IsUpperTriangular) (i : Fin n) :
    (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hl|hl
    · rw [ha hl,zero_mul]
    · rw [hb hl,mul_zero]
  · simp

theorem Tri.ratio (a : Tri A g b) (c : Tri B g b) (i : Fin n) :
    (A*B⁻¹) i i = (‖(A*B⁻¹) i i‖ : ℂ) := by
  let := c.unit.invertible
  have h : B⁻¹ i i * B i i = 1 := by
    rw [← upper_diag c.inverse c.upper, inv_mul_of_invertible, Matrix.one_apply_eq]
  rw [upper_diag a.upper c.inverse, eq_inv_of_mul_eq_one_left h,norm_mul,norm_inv,
    Complex.ofReal_mul,Complex.ofReal_inv,← a.diag,← c.diag]

def Delta (A B : CM n) (d : ℝ) := ∀ x, |energy (A *ᵥ x) - energy (B *ᵥ x)| ≤ d*energy x

theorem Delta.symm {d : ℝ} (h : Delta A B d) : Delta B A d := by
  intro x; rw [abs_sub_comm]; exact h x

def unitVec (i : Fin n) : CV n := Pi.single i 1

theorem Tri.image (a : Tri A g b) (i : Fin n) : A *ᵥ (A⁻¹ *ᵥ unitVec i) = unitVec i := by
  let := a.unit.invertible
  rw [mulVec_mulVec,mul_inv_of_invertible,one_mulVec]

theorem Tri.bound (a : Tri A g b) (i : Fin n) : g*energy (A⁻¹ *ᵥ unitVec i) ≤ 1 := by
  refine (a.lo _).trans ?_
  rw [a.image,unitVec,en_single]

theorem ratio_hi (_a : Tri A g b) (c : Tri B g b) (hp : 0 ≤ δ)
    (h : Delta A B (δ*g)) (i : Fin n) : ‖(A*B⁻¹) i i‖ ≤ 1+δ := by
  have ht := (abs_le.mp (h (B⁻¹ *ᵥ unitVec i))).2
  rw [c.image,mulVec_mulVec, unitVec,en_single,mulVec_single_one] at ht
  have hs := en_component ((A*B⁻¹).col i) i
  have hv := mul_le_mul_of_nonneg_left (c.bound i) hp
  unfold unitVec at hv
  simp only [Matrix.col_apply] at hs
  nlinarith

theorem ratio_diag (a : Tri A g b) (c : Tri B g b) (hp : 0 ≤ δ)
    (h : Delta A B (δ*g)) (i : Fin n) : ‖(A*B⁻¹) i i - 1‖ ≤ δ := by
  let := a.unit.invertible
  let := c.unit.invertible
  have he : ‖(A*B⁻¹) i i‖ * ‖(B*A⁻¹) i i‖ = 1 := by
    rw [← norm_mul,← upper_diag (a.upper.mul c.inverse) (c.upper.mul a.inverse),
      ← mul_assoc, inv_mul_cancel_right_of_invertible,mul_inv_of_invertible,Matrix.one_apply_eq,norm_one]
  have ht := ratio_hi a c hp h i
  have hu := mul_le_mul_of_nonneg_left (ratio_hi c a hp h.symm i) (norm_nonneg ((A*B⁻¹) i i))
  rw [a.ratio c i, ← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_le]
  constructor
  · by_cases hx : ‖(A*B⁻¹) i i‖ ≤ 1
    · linarith [mul_le_mul_of_nonneg_left hx hp]
    · linarith
  · linarith

theorem parallelogram (x y : CV n) :
    energy (x+y) + energy (x-y) = 2*energy x + 2*energy y := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem ratio_part (a : Tri A g b) (c : Tri B g b) (hp : 0 ≤ δ)
    (h : Delta A B (δ*g)) {i j : Fin n} (hij : i < j) (z : ℂ) (hz : ‖z‖ = 1) :
    |(z*((A*B⁻¹) i j)).re| ≤ δ := by
  let x := A⁻¹ *ᵥ unitVec i
  let y := B⁻¹ *ᵥ unitVec j
  have hx : g*energy x ≤ 1 := a.bound i
  have hy : g*energy y ≤ 1 := c.bound j
  have ex : A *ᵥ x = unitVec i := a.image i
  have ey : B *ᵥ y = unitVec j := c.image j
  have h0 : (B *ᵥ x) j = 0 := by
    unfold x unitVec; rw [mulVec_mulVec,mulVec_single_one]; exact (c.upper.mul a.inverse) hij
  have h1 : (A *ᵥ y) i = (A*B⁻¹) i j := by
    unfold y unitVec; rw [mulVec_mulVec,mulVec_single_one]; rfl
  have test (v : ℂ) (hv : ‖v‖ = 1) :
      |(1+energy (A *ᵥ y)+2*(v*((A*B⁻¹) i j)).re) - (1+energy (B *ᵥ x))| ≤
      δ*g*energy (x+v • y) := by
    have he : energy (B *ᵥ x + v • unitVec j) = 1 + energy (B *ᵥ x) := by
      rw [← en_unit (show ‖v⁻¹‖ = 1 by simp [hv]), smul_add,inv_smul_smul₀
        (by intro ht; simp [ht] at hv : v ≠ 0),add_comm,unitVec,en_single_add,
        en_unit (by simp [hv]),Pi.smul_apply,h0]
      simp
    have ht := h (x + v • y)
    rw [mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,ex,ey,he,unitVec,en_single_add,
      en_unit hv,Pi.smul_apply,smul_eq_mul,h1] at ht
    exact ht
  have hs : δ*g*energy (x+z • y) + δ*g*energy (x-z • y) ≤ 4*δ := by
    rw [← mul_add,parallelogram,en_unit hz]
    linarith [mul_le_mul_of_nonneg_left hx hp,mul_le_mul_of_nonneg_left hy hp]
  have ht := test z hz
  have hm := test (-z) (by simp [hz])
  rw [neg_smul,← sub_eq_add_neg,neg_mul,Complex.neg_re] at hm
  rw [abs_le] at hm ht ⊢
  constructor <;> linarith

theorem phase_bound (z : ℂ) (hp : 0 ≤ δ) (h : ∀ v : ℂ, ‖v‖ = 1 → |(v*z).re| ≤ δ) :
    ‖z‖ ≤ δ := by
  by_cases hz : z = 0
  · simpa [hz]
  have ht : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have he := h (conj z/‖z‖) (by simp [ht])
  rw [div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div,sq, mul_div_cancel_right₀ _ ht,Complex.ofReal_re,abs_of_nonneg (norm_nonneg _)] at he
  exact he

theorem factor_diff (a : Tri A g b) (c : Tri B g b) (hp : 0 ≤ δ)
    (h : Delta A B (δ*g)) (x : CV n) :
    energy (A *ᵥ x - B *ᵥ x) ≤ (n*(δ))^2 * (b*energy x) := by
  let M := A*B⁻¹-1
  have hm (i j) : ‖M i j‖ ≤ δ := by
    unfold M; rw [Matrix.sub_apply,Matrix.one_apply]
    split
    · subst j; linarith [ratio_diag a c hp h i]
    · rename_i hj
      rw [sub_zero]
      rcases lt_or_gt_of_ne hj with hl|hl
      · exact phase_bound _ hp (ratio_part a c hp h hl)
      · rw [(a.upper.mul c.inverse) hl,norm_zero]; positivity
  have ht : (∑ i, energy (M i)) ≤ (n*(δ))^2 := by
    have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hm i j) 2
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
    exact hl.trans (le_of_eq (by ring))
  let := c.unit.invertible
  rw [show A *ᵥ x - B *ᵥ x = M *ᵥ B *ᵥ x by
    unfold M; rw [sub_mulVec,one_mulVec,mulVec_mulVec,inv_mul_cancel_right_of_invertible]]
  exact (en_mat M _).trans (mul_le_mul ht (c.hi x) (en_pos _) (sq_nonneg _))

end
end AdvancedEncryption.ExpLUT.Practical.Source

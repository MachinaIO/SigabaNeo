import PE.ExpLUT.Practical.Source.Numbers

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open scoped ComplexConjugate
variable {m n : ℕ}
abbrev CV (n : ℕ) := Fin n → ℂ
abbrev CM (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-! Energy inequalities over complex vectors, in squared units. -/

def energy (x : ι → ℂ) := ∑ i, ‖x i‖^2

theorem en_pos (x : ι → ℂ) : 0 ≤ energy x := by unfold energy; positivity

theorem en_component (x : ι → ℂ) (i : ι) : ‖x i‖^2 ≤ energy x :=
  Finset.single_le_sum (f := fun k => ‖x k‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem en_zero (x : ι → ℂ) (h : energy x ≤ 0) : x = 0 := by
  funext i
  exact norm_eq_zero.mp (le_antisymm
    (by nlinarith [le_trans (en_component x i) h]) (norm_nonneg _))

theorem en_single [DecidableEq ι] (i : ι) : energy (Pi.single i 1 : ι → ℂ) = 1 := by
  simp [energy,Pi.single_apply,apply_ite,ite_pow]

theorem en_single_add [DecidableEq ι] (i : ι) (x : ι → ℂ) :
    energy (Pi.single i 1 + x) = 1 + energy x + 2*(x i).re := by
  have hv (z w : ℂ) : ‖z+w‖^2 = ‖z‖^2 + ‖w‖^2 + 2*(conj z*w).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  simp only [energy,Pi.add_apply,hv,Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show (∑ j, ‖(Pi.single i 1 : ι → ℂ) j‖ ^ 2) = 1 from en_single _]
  simp [Pi.single_apply,apply_ite,ite_mul]

theorem en_unit {z : ℂ} (h : ‖z‖ = 1) (x : ι → ℂ) : energy (z • x) = energy x := by
  simp [energy,h]

theorem en_conj (x : ι → ℂ) : energy (fun i => conj (x i)) = energy x := by
  simp [energy]

theorem en_split (x y : ι → ℂ) (a : ℝ) (ha : 0 < a) :
    energy (x+y) ≤ (1+a)*energy x + (1+a⁻¹)*energy y := by
  unfold energy
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  apply (mul_le_mul_iff_right₀ ha).mp
  field_simp
  nlinarith [sq_nonneg (a*‖x i‖-‖y i‖)]

theorem en_add (x y : ι → ℂ) : energy (x+y) ≤ 2*energy x + 2*energy y := by
  simpa [one_add_one_eq_two] using en_split x y 1 one_pos

theorem en_sub (x y : ι → ℂ) : energy (x-y) ≤ 2*energy x + 2*energy y := by
  simpa [sub_eq_add_neg, energy] using en_add x (-y)

theorem en_change {x y : ι → ℂ} {a b : ℝ} (ha : 0 < a) (hb : energy y ≤ b)
    (he : energy (x-y) ≤ a^2*b) :
    |energy x - energy y| ≤ (2*a+a^2)*b := by
  have h := en_split y (x-y) a ha
  rw [add_sub_cancel] at h
  have g := en_split x (y-x) a ha
  rw [add_sub_cancel,show energy (y-x) = energy (x-y) by simp [energy,norm_sub_rev]] at g
  have hp := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+a⁻¹ by positivity)
  rw [show (1+a⁻¹)*(a^2*b) = (a+a^2)*b by field_simp; ring] at hp
  have hn := (en_pos y).trans hb
  rw [abs_le]
  constructor
  · by_cases hl : energy x ≤ b
    · linarith [mul_le_mul_of_nonneg_left hl ha.le]
    · linarith [mul_nonneg (show 0 ≤ 2*a+a^2 by positivity) hn]
  · linarith [mul_le_mul_of_nonneg_left hb ha.le]

theorem sum_norm_sq (x y : ι → ℂ) :
    ‖∑ i, x i*y i‖^2 ≤ energy x * energy y := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

theorem en_mat (M : Matrix ι κ ℂ) (x : κ → ℂ) :
    energy (M *ᵥ x) ≤ (∑ i, energy (M i)) * energy x := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => sum_norm_sq (M i) x

end
end AdvancedEncryption.ExpLUT.Practical.Source

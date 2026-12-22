import PE.ExpLUT.Practical.Source.Size

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}

variable {n k : ℕ}

def dual (V : Fin k → CV n) (i : Fin n) (h : Fin k) := conj (V h i)

theorem dual_bound {V : Fin k → CV n} (h : LDL.SpectralBound (dual V) s) :
    LDL.SpectralBound V s := by
  intro x
  let y (j) := ∑ i, conj (V j i)*x i
  let z (i) := ∑ j, conj (dual V i j)*y j
  have hy : ∑ i, conj (z i)*x i = (energy y:ℂ) := by
    simp only [z,map_sum,map_mul,starRingEnd_self_apply,Finset.sum_mul,dual]
    rw [Finset.sum_comm]
    simp only [energy,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    conv_rhs => lhs; unfold y
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hl := sum_norm_sq (fun i => conj (z i)) x
  rw [hy,en_conj,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hl
  have hz : energy z ≤ s^2 * energy y := h y
  change energy y ≤ s^2*energy x
  by_cases hp : 0 < energy y
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith [mul_le_mul_of_nonneg_right hz (en_pos x)]
  · exact (le_of_not_gt hp).trans (mul_nonneg (sq_nonneg _) (en_pos x))

theorem gram_bound {V : Fin k → CV n} (D : Fin n → ℝ) (L : Fin n → CV n)
    (hd : ∀ i, 0 ≤ D i)
    (he : ∀ i j, LDL.covariance (s^2) 1 V i j = ∑ r, LDL.rankOne (L r) (D r) i j) :
    LDL.SpectralBound V s := by
  intro x
  have h (l : CV n) (d : ℝ) : LDL.form (LDL.rankOne l d) x =
      d * ‖∑ i, conj (l i) * x i‖ ^ 2 := by
    let v := fun _ : Fin 1 => l
    have hv : LDL.covariance 0 (-d) v = LDL.rankOne l d := by
      funext i j
      simp [LDL.covariance,v,LDL.rankOne]
      ring
    rw [← hv,LDL.covariance_form]
    simp [v]
  have h₁ : 0 ≤ LDL.form (LDL.covariance (s^2) 1 V) x := by
    simp only [LDL.form,he,Finset.mul_sum,Finset.sum_mul]
    rw [show (∑ i, ∑ j, ∑ r, conj (x i)*LDL.rankOne (L r) (D r) i j*x j) =
        ∑ r, ∑ i, ∑ j, conj (x i)*LDL.rankOne (L r) (D r) i j*x j by
          rw [Finset.sum_comm (f := fun r i => ∑ j, conj (x i)*LDL.rankOne (L r) (D r) i j*x j)]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm,Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    change 0 ≤ LDL.form (LDL.rankOne (L i) (D i)) x
    rw [h]
    exact mul_nonneg (hd i) (sq_nonneg _)
  rw [LDL.covariance_form,one_mul] at h₁
  exact sub_nonneg.mp h₁

end
end AdvancedEncryption.ExpLUT.Practical.Source

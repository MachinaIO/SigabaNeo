import PE.ExpLUT.Practical.FastTransform.Radial

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

theorem dual_pair (M : Fin n → CV n) (x y : CV n) :
    ∑ i, conj (action (Source.dual M) y i)*x i =
      ∑ j, conj (y j)*action M x j := by
  simp only [Source.dual,action,map_sum,map_mul,starRingEnd_self_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dual_sq (x : CV n) : ‖∑ i, conj (x i)*x i‖^2 = energy x ^ 2 := by
  rw [show (∑ i, conj (x i)*x i) = (energy x : ℂ) by
    simp only [energy,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq],
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem Radial.dual {M : Fin n → CV n} (h : Radial M) (hn : 0 < n) :
    Radial (Source.dual M) := by
  have h₁ (x : CV n) : ((1-radialError)*n)*energy x ≤ energy (action M x) := by
    linarith only [(abs_le.mp (h x)).1]
  have h₂ (x : CV n) : energy (action M x) ≤ ((1+radialError)*n)*energy x := by
    linarith only [(abs_le.mp (h x)).2]
  have hc : 0 < (1-radialError)*n := mul_pos (by norm_num [radialError]) (by positivity)
  have hi : Function.Injective (Matrix.mulVecLin (Matrix.of M)) := by
    intro x y hxy
    have hz : action M (x-y) = 0 := by
      change (Matrix.of M).mulVecLin (x-y) = 0
      rw [map_sub,hxy,sub_self]
    apply sub_eq_zero.mp
    have hh := h₁ (x-y)
    rw [hz,show energy (0 : CV n) = 0 by simp [energy]] at hh
    exact en_zero _ (nonpos_of_mul_nonpos_right hh hc)
  intro y
  let v := action (Source.dual M) y
  have hlo : ((1-radialError)*n)*energy y ≤ energy v := by
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi y
    change action M x = y at hx
    have ha := h₁ x
    rw [hx] at ha
    have hb := sum_norm_sq (fun i => conj (action (Source.dual M) y i)) x
    rw [dual_pair,hx,dual_sq,en_conj] at hb
    by_cases hp : 0 < energy y
    · apply (mul_le_mul_iff_right₀ hp).mp
      have hz := mul_le_mul_of_nonneg_left hb hc.le
      change energy y * _ ≤ energy y * energy (action (Source.dual M) y)
      linarith only [hz,mul_le_mul_of_nonneg_left ha (en_pos (action (Source.dual M) y))]
    · exact (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hp)).trans (en_pos _)
  have hhi : energy v ≤ ((1+radialError)*n)*energy y := by
    have hb := sum_norm_sq (fun i => conj (y i)) (action M v)
    rw [← dual_pair,show action (Source.dual M) y = v from rfl,dual_sq,en_conj] at hb
    by_cases hp : 0 < energy v
    · apply (mul_le_mul_iff_right₀ hp).mp
      linarith only [hb,mul_le_mul_of_nonneg_left (h₂ v) (en_pos y)]
    · exact (le_of_not_gt hp).trans (mul_nonneg (by unfold radialError;positivity) (en_pos _))
  rw [abs_le]
  change -_ ≤ energy v - _ ∧ energy v - _ ≤ _
  constructor <;> linarith only [hlo,hhi]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

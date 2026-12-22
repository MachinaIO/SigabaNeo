import PE.ExpLUT.Practical.SourceTVChecks

namespace AdvancedEncryption.ExpLUT.Practical.Source.Strict
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m d : ℕ}
variable {s γ K L U e t h g b δ : ℝ}

open Finset

def tone (m : ℕ) := Complex.exp (((Real.pi/(m:ℝ):ℝ):ℂ)*Complex.I)^2

theorem tone_unit (m : ℕ) : ‖tone m‖ = 1 := by
  rw [tone,norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow]

theorem tone_eq (d : ℕ) : tone (2^d) = exactRoot d ^ 4 := by
  rw [tone,root_exp,← Complex.exp_nat_mul,← Complex.exp_nat_mul,angle, inv_pow]
  push_cast
  congr 1
  ring

theorem tone_primitive (hm : 0 < m) : IsPrimitiveRoot (tone m) m := by
  rw [tone,← Complex.exp_nat_mul]
  convert Complex.isPrimitiveRoot_exp m hm.ne' using 2
  push_cast
  ring

theorem chord {k : ℕ} (hk : k < m) :
    4 * min (k:ℝ) (m-k:ℝ) ≤ m * ‖tone m ^ k - 1‖ := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h' : (k:ℝ) < m := by exact_mod_cast hk
  let x := (k:ℝ) * (Real.pi/m)
  let z := Complex.exp ((x:ℂ)*Complex.I)
  have hz : ‖z‖ = 1 := by simp [z]
  have he : tone m ^ k = z ^ 2 := by
    rw [tone,pow_right_comm,← Complex.exp_nat_mul]
    simp only [z,x,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  have hs : 2*Real.sin x ≤ ‖tone m ^ k - 1‖ := by
    rw [he,show z^2-1 = (z-conj z)*z by rw [sub_mul,unimodular z hz,sq],norm_mul,hz,mul_one]
    refine le_trans ?_ (Complex.im_le_norm _)
    simp [z,two_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hm.le)
  have hp := Real.pi_pos
  have hx : (m:ℝ)*x = k*Real.pi := by unfold x; field_simp
  rcases le_total x (Real.pi/2) with h|h
  · have h₀ := mul_le_mul_of_nonneg_left (Real.mul_le_sin (by unfold x; positivity) h) hm.le
    have hh : (m:ℝ)*(2/Real.pi*x) = 2*k := by unfold x; field_simp
    linarith [min_le_left (k:ℝ) (m-k)]
  · have h₀ : 0 ≤ Real.pi-x := by
      apply nonneg_of_mul_nonneg_right _ hm
      linarith [mul_le_mul_of_nonneg_right h'.le hp.le]
    have h₁ := mul_le_mul_of_nonneg_left (Real.mul_le_sin h₀ (by linarith)) hm.le
    rw [Real.sin_pi_sub] at h₁
    have hh : (m:ℝ)*(2/Real.pi*(Real.pi-x)) = 2*(m-k:ℝ) := by unfold x; field_simp
    linarith [min_le_right (k:ℝ) (m-k)]

def harmonic (m : ℕ) : ℝ := ∑ i ∈ range m, 1 / ((i:ℝ)+1)

theorem harmonic_two (d : ℕ) : harmonic (2^d) ≤ (d:ℝ)+1 := by
  induction d with
  | zero => simp [harmonic]
  | succ d ih =>
    have h : (∑ i ∈ range (2^d), 1 / ((((2^d:ℕ)+i:ℕ):ℝ)+1)) ≤ 1 := by
      refine (sum_le_sum (g := fun _ => 1/(2^d:ℝ)) fun i _ => ?_).trans ?_
      · apply one_div_le_one_div_of_le (by positivity)
        push_cast; linarith [(Nat.cast_nonneg (α := ℝ) i)]
      · rw [sum_const,card_range,nsmul_eq_mul]; push_cast; exact le_of_eq (by field_simp)
    unfold harmonic at ih ⊢
    rw [pow_succ, mul_two,sum_range_add,Nat.cast_succ]
    linarith

theorem cancel_geom {z : ℂ} (hz : z^m = 1) (hne : z ≠ 1) :
    ∑ i ∈ range m, z^i = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [geom_sum_mul,hz,sub_self,zero_mul]

/-- Unnormalized coefficients of the periodic relative error. -/
def coef (m : ℕ) (f : ℕ → ℂ) (k : ℕ) :=
  ∑ i ∈ range m, f i * (conj (tone m ^ k))^i

theorem invert (hm : 0 < m) (f : ℕ → ℂ) (a : ℕ) :
    (∑ k ∈ range m, coef m f k * (tone m ^ k)^a) = m * f (a%m) := by
  have ht := tone_primitive hm
  have hu : ‖tone m ^ (a%m)‖ = 1 := by simp [norm_pow,tone_unit]
  have eq (i k : ℕ) : f i * (conj (tone m ^ k))^i * (tone m ^ k)^a =
      f i * (conj (tone m ^ i) * tone m ^ (a%m))^k := by
    rw [← map_pow,pow_right_comm _ k i,pow_right_comm _ k a,← pow_eq_pow_mod a ht.pow_eq_one,
      mul_pow,map_pow,map_pow,mul_assoc]
  simp only [coef,sum_mul,eq]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_eq_single_of_mem (a%m) (mem_range.mpr (Nat.mod_lt _ hm))]
  · rw [unimodular _ hu]; simp [mul_comm]
  intro i hi hne
  rw [cancel_geom, mul_zero]
  · rw [mul_pow,← map_pow,pow_right_comm _ i,pow_right_comm _ (a%m),ht.pow_eq_one];simp
  · intro h
    have hi' : ‖tone m^i‖ = 1 := by simp [tone_unit,norm_pow]
    have h₀ := unimodular _ hi'
    apply hne
    exact ht.pow_inj (mem_range.mp hi) (Nat.mod_lt _ hm)
      (mul_left_cancel₀ (by intro e;rw [e,zero_mul] at h₀;exact zero_ne_one h₀) (h₀.trans h.symm))

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict

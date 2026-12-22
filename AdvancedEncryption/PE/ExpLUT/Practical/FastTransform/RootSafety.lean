import PE.ExpLUT.Practical.FastTransform.Raw

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

theorem half_guard {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 2) :
    (0 ≤ quantize 64 (x/2) ∧ quantize 64 (x/2) ≤ 1) ∧
    (0 ≤ half x ∧ half x ≤ 1) := by
  have hc : 0 ≤ quantize 64 (x/2) ∧ quantize 64 (x/2) ≤ 1 := by
    unfold quantize decode trunc
    rw [ite_eq_left (by positivity)]
    constructor
    · have hf := Int.floor_nonneg.mpr (show 0 ≤ x/2 * 2^64 by positivity)
      exact div_nonneg (by exact_mod_cast hf) (by positivity)
    · exact ((div_le_iff₀ (by positivity)).mpr (Int.floor_le _)).trans (by linarith)
  exact ⟨hc,root_nonneg _ _,(root_le _ hc.1).trans
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hc.2]⟩)⟩

theorem primitive_guard (d : ℕ) :
    (0 ≤ (primitive d).re ∧ (primitive d).re ≤ 1) ∧
    (0 ≤ (primitive d).im ∧ (primitive d).im ≤ 1) := by
  induction d with
  | zero => simp [primitive]
  | succ d ih =>
    obtain ⟨h,g⟩ := ih.1
    rw [primitive]
    exact ⟨(half_guard (by linarith : 0 ≤ 1+(primitive d).re) (by linarith)).2,
      (half_guard (by linarith : 0 ≤ 1-(primitive d).re) (by linarith)).2⟩

theorem root_inputs (d : ℕ) :
    let u := (rawPrimitive d).re
    ∀ z ∈ ({rawOne + u,rawOne - u} : Finset ℤ),
      0 ≤ z ∧ z ≤ 2^65 ∧ 0 ≤ mul 64 z (2^63) ∧ mul 64 z (2^63) ≤ rawOne := by
  have eq : decode 64 (rawPrimitive d).re = (primitive d).re := congrArg Complex.re (raw_primitive d)
  obtain ⟨h,g⟩ := (primitive_guard d).1
  rw [← eq,decode] at h g
  have hh : 0 ≤ (rawPrimitive d).re ∧ (rawPrimitive d).re ≤ 2^64 := by
    exact_mod_cast (show 0 ≤ ((rawPrimitive d).re:ℝ) ∧ ((rawPrimitive d).re:ℝ) ≤ 2^64 by
      constructor <;> linarith)
  intro u z hz
  simp only [Finset.mem_insert,Finset.mem_singleton,u,rawOne] at hz
  have hl : 0 ≤ z ∧ z ≤ 2^65 := by omega
  have hc := (half_guard (x := decode 64 z) (div_nonneg (by exact_mod_cast hl.1) (by positivity))
    (by unfold decode;have : (z:ℝ) ≤ 2^65 := by exact_mod_cast hl.2
        linarith)).1
  rw [div_eq_mul_inv,← show decode 64 (2^63) = 2⁻¹ by norm_num [decode],← mul_eq,decode] at hc
  refine ⟨hl.1,hl.2,?_⟩
  unfold rawOne
  have hl' := (le_div_iff₀ (by positivity : (0:ℝ) < 2^64)).mp hc.1
  have hu' := (div_le_iff₀ (by positivity : (0:ℝ) < 2^64)).mp hc.2
  rw [zero_mul] at hl'
  rw [one_mul] at hu'
  exact_mod_cast And.intro hl' hu'

theorem root_storage (hd : d ≤ 14) (hi : k ≤ 16384) (q : ℕ) :
    ‖readC (turnC (rawPower (rawPrimitive d) k) q)‖ ≤ 1.001 := by
  rw [raw_turn,raw_power,raw_primitive]
  refine (norm_le_norm_sub_add _ (Complex.I^q * exactRoot d ^ k)).trans ?_
  rw [norm_mul (Complex.I^q) (exactRoot d ^ k),norm_pow,Complex.norm_I,one_pow,
    norm_pow,unit_root,one_pow]
  linarith only [table_error hd hi q]

theorem twiddle_index (hn : n = 2^d) (hk : k < d) {j : ℕ} (hj : j < 2^k) :
    j*(2*n / 2^(k+1)) < n := by
  have he : 2^k * (2*n / 2^(k+1)) = n := by
    rw [pow_succ',Nat.mul_div_mul_left _ _ (by decide),Nat.mul_div_cancel']
    rw [hn];exact pow_dvd_pow _ hk.le
  have hp : 0 < 2*n / 2^(k+1) := by
    apply Nat.div_pos _ (by positivity)
    rw [hn,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk.le)
  exact (Nat.mul_lt_mul_of_pos_right hj hp).trans_eq he

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

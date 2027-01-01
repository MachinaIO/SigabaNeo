import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Power-of-two bounds for finite counts and statistical errors -/

namespace SigabaNeo.Probability.PowerBounds

open scoped ENNReal

/-! ### Powers of two -/

theorem pmono {a α β : ℕ} (h : a ≤ 2 ^ α) (hαβ : α ≤ β) : a ≤ 2 ^ β :=
  h.trans (Nat.pow_le_pow_right (by norm_num) hαβ)

theorem pmul {a b α β : ℕ} (ha : a ≤ 2 ^ α) (hb : b ≤ 2 ^ β) : a * b ≤ 2 ^ (α + β) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem padd {a b α : ℕ} (ha : a ≤ 2 ^ α) (hb : b ≤ 2 ^ α) : a + b ≤ 2 ^ (α + 1) := by
  rw [pow_succ]; omega

/-! ### Generic real and extended-real bounds -/

/-- **The leftover-hash term**: `P · √(A · 2^{−m}) / 2 ≤ 2^{−e}` when `P ≤ 2^p`, `A ≤ 2^a` and
`a + 2 (p + e) ≤ m`. -/
theorem lhl_le (P A : ℕ) {p a m e : ℕ} (hP : P ≤ 2 ^ p) (hA : A ≤ 2 ^ a) (h : a + 2 * (p + e) ≤ m) :
    ENNReal.ofReal (P * (Real.sqrt (A * (2 ^ m : ℝ)⁻¹) / 2)) ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have hA' : (A : ℝ) ≤ 2 ^ a := by exact_mod_cast hA
  have hP' : (P : ℝ) ≤ 2 ^ p := by exact_mod_cast hP
  have hm : (2 : ℝ) ^ m = 2 ^ a * ((2 : ℝ) ^ (p + e)) ^ 2 * 2 ^ (m - (a + 2 * (p + e))) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have h1 : (A : ℝ) * (2 ^ m)⁻¹ ≤ (((2 : ℝ) ^ (p + e))⁻¹) ^ 2 := by
    rw [hm, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_pow]
    have h2 : (1 : ℝ) ≤ 2 ^ (m - (a + 2 * (p + e))) := one_le_pow₀ (by norm_num)
    have h3 : (0 : ℝ) < ((2 : ℝ) ^ (p + e)) ^ 2 := by positivity
    calc (A : ℝ) ≤ 2 ^ a := hA'
      _ ≤ 2 ^ a * 2 ^ (m - (a + 2 * (p + e))) := le_mul_of_one_le_right (by positivity) h2
      _ = _ := by field_simp
  have hs : Real.sqrt (A * (2 ^ m : ℝ)⁻¹) ≤ ((2 : ℝ) ^ (p + e))⁻¹ :=
    (Real.sqrt_le_sqrt h1).trans (Real.sqrt_sq (by positivity)).le
  have hs0 : 0 ≤ Real.sqrt (A * (2 ^ m : ℝ)⁻¹) := Real.sqrt_nonneg _
  have hr : (P : ℝ) * (Real.sqrt (A * (2 ^ m : ℝ)⁻¹) / 2) ≤ ((2 : ℝ) ^ e)⁻¹ := by
    calc (P : ℝ) * (Real.sqrt (A * (2 ^ m : ℝ)⁻¹) / 2) ≤ 2 ^ p * ((2 : ℝ) ^ (p + e))⁻¹ := by
          gcongr
          · linarith
      _ = ((2 : ℝ) ^ e)⁻¹ := by
          rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine (ENNReal.ofReal_le_ofReal hr).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

/-- `c · X / 2^f ≤ 2^{−e}` when `c ≤ 2^p`, `X ≤ 2^x` and `p + x + e ≤ f`. -/
theorem count_div_le (c X : ℕ) {p x e f : ℕ} (hc : c ≤ 2 ^ p) (hX : X ≤ 2 ^ x)
    (h : p + x + e ≤ f) :
    (c : ℝ≥0∞) * ((X : ℝ≥0∞) / ((2 ^ f : ℕ) : ℝ≥0∞)) ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have hcX : c * X ≤ 2 ^ (f - e) := pmono (pmul hc hX) (by omega)
  have hf : ((2 ^ f : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (f - e) * 2 ^ e := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]; push_cast; rfl
  rw [← mul_div_assoc, hf]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm ((2 : ℝ≥0∞) ^ (f - e)), ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
  exact_mod_cast hcX

/-- `c · (X · 2^{−f}) ≤ 2^{−e}` when `c ≤ 2^p`, `X ≤ 2^x` and `p + x + e ≤ f`. -/
theorem count_mul_inv_le (c X : ℕ) {p x e f : ℕ} (hc : c ≤ 2 ^ p) (hX : X ≤ 2 ^ x)
    (h : p + x + e ≤ f) :
    (c : ℝ≥0∞) * ((X : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ f)⁻¹) ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have := count_div_le c X hc hX h
  rwa [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat] at this

end SigabaNeo.Probability.PowerBounds

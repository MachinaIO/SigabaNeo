import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed

/-! The fixed-point constant `pi_up` of `cuda/fixed.cuh` is `π` rounded up to 224 fractional
bits. The bound follows from Machin's formula `π = 16 arctan (1/5) - 4 arctan (1/239)` and
the alternating partial sums of the arctangent series, evaluated over `ℚ` by the kernel. -/
namespace SigabaNeo.Lattices.GPU.Trapdoor

/-- The eight little-endian 32-bit limbs of `pi_up` in `cuda/fixed.cuh`, read as one natural
number with 224 fractional bits. -/
def piUp : ℕ := 0x3243f6a8885a308d313198a2e03707344a4093822299f31d0082efa99

/-- The first `n` terms of the arctangent series at a rational point. -/
private def arctanSum (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => arctanSum x n + (-1) ^ n * (x ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ))

private theorem arctanSum_cast (x : ℚ) (n : ℕ) :
    (arctanSum x n : ℝ) =
      ∑ i ∈ Finset.range n, (-1) ^ i * ((x : ℝ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
  induction n with
  | zero => simp [arctanSum]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [arctanSum]

/-- Even partial sums lie below the arctangent and odd partial sums above it. -/
private theorem arctanSum_bounds (x : ℚ) (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) :
    (arctanSum x (2 * k) : ℝ) ≤ Real.arctan x ∧
      Real.arctan x ≤ (arctanSum x (2 * k + 1) : ℝ) := by
  have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have hx1 : (x : ℝ) < 1 := by exact_mod_cast h1
  have hs := (Real.hasSum_arctan (x := x)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)).tendsto_sum_nat
  simp only [mul_div_assoc] at hs
  have ha : Antitone (fun i : ℕ => (x : ℝ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hp : (x : ℝ) ^ (2 * (n + 1) + 1) ≤ (x : ℝ) ^ (2 * n + 1) :=
      pow_le_pow_of_le_one hx0 hx1.le (by omega)
    have hd : ((2 * n + 1 : ℕ) : ℝ) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_le_div₀ (pow_nonneg hx0 _) hp hpos hd
  rw [arctanSum_cast, arctanSum_cast]
  exact ⟨ha.alternating_series_le_tendsto hs k, ha.tendsto_le_alternating_series hs k⟩

/-- `piUp / 2^224` is an upper bound of `π` within one unit in the last place. -/
theorem piUp_bounds :
    Real.pi ≤ (piUp : ℝ) / 2 ^ 224 ∧ (piUp : ℝ) / 2 ^ 224 ≤ Real.pi + 1 / 2 ^ 224 := by
  have h5 := arctanSum_bounds 5⁻¹ (by norm_num) (by norm_num) 27
  have h239 := arctanSum_bounds 239⁻¹ (by norm_num) (by norm_num) 8
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hu : 16 * arctanSum 5⁻¹ (2 * 27 + 1) - 4 * arctanSum 239⁻¹ (2 * 8) ≤
      (piUp : ℚ) / 2 ^ 224 := by decide +kernel
  have hl : (piUp : ℚ) / 2 ^ 224 - 1 / 2 ^ 224 ≤
      16 * arctanSum 5⁻¹ (2 * 27) - 4 * arctanSum 239⁻¹ (2 * 8 + 1) := by decide +kernel
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  push_cast at h5 h239 hu' hl'
  constructor <;> linarith

end SigabaNeo.Lattices.GPU.Trapdoor

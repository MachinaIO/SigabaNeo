import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Alternating Taylor bounds for the negative exponential

For `0 ≤ t ≤ 1` the terms `t ^ i / i !` decrease, so the partial sums of the alternating
series of `exp (-t)` bracket its value. Partial sums with an even number of terms lie below
and those with an odd number of terms lie above. `exp_neg_taylor_four_five` specializes this
to the degree-five and degree-four polynomials used by `compare` in `cuda/gaussian.cuh`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Finset

/-- Even partial sums of the alternating exponential series lie below `exp (-t)` and odd
partial sums lie above it, for `0 ≤ t ≤ 1`. -/
theorem exp_neg_alternating_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℕ) :
    ∑ i ∈ range (2 * k), (-1) ^ i * (t ^ i / (i.factorial : ℝ)) ≤ Real.exp (-t) ∧
      Real.exp (-t) ≤ ∑ i ∈ range (2 * k + 1), (-1) ^ i * (t ^ i / (i.factorial : ℝ)) := by
  have hs : Filter.Tendsto
      (fun n => ∑ i ∈ range n, (-1) ^ i * (t ^ i / (i.factorial : ℝ)))
      Filter.atTop (nhds (Real.exp (-t))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (-t)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at h
    refine h.congr fun n => Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow, mul_div_assoc]
  have ha : Antitone (fun i : ℕ => t ^ i / (i.factorial : ℝ)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hf' : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (n + 1).factorial_pos
    rw [div_le_div_iff₀ hf' hf, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn : t ≤ ((n + 1 : ℕ) : ℝ) := h1.trans (by exact_mod_cast Nat.succ_pos n)
    have hp : 0 ≤ t ^ n * (n.factorial : ℝ) := mul_nonneg (pow_nonneg h0 n) hf.le
    calc t ^ n * t * (n.factorial : ℝ) = t ^ n * (n.factorial : ℝ) * t := by ring
      _ ≤ t ^ n * (n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hn hp
      _ = t ^ n * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) := by ring
  exact ⟨ha.alternating_series_le_tendsto hs k, ha.tendsto_le_alternating_series hs k⟩

/-- The degree-five Taylor polynomial of `exp (-t)` lies below it and the degree-four
polynomial lies above it, for `0 ≤ t ≤ 1`. -/
theorem exp_neg_taylor_four_five {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ≤ Real.exp (-t) ∧
      Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
  have h3 := (exp_neg_alternating_bounds h0 h1 3).1
  have h2 := (exp_neg_alternating_bounds h0 h1 2).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h3 h2
  constructor <;> linarith

end SigabaNeo.Lattices.GPU.Trapdoor

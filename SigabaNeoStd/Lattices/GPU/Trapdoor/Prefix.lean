import SigabaNeoStd.Lattices.GPU.Trapdoor.Filter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Trial

/-!
# The scalar prefix test agrees with the exact comparison

`compare` in `cuda/gaussian.cuh` looks at the leading 26 bits of the 192-bit comparison coin
and at a floating-point enclosure of `exp (-π u)`. Whenever it answers `yes` or `no`, the
exact comparison of the whole coin with the fixed-point cutoff gives the same answer
(`ScalarFilter.exact`). At most 256 of the `2^26` prefixes are left undecided
(`ScalarFilter.sparse`).

The acceptance branch needs a little room, because the fixed-point cutoff may fall short of
`2^b exp (-π u)` by `2^-190`. The room comes from the strict comparison in the CUDA code and
from the fact that the scaled lower bound is a double: once it is at least one, it is a
multiple of `2^-52`, so it exceeds the integer `prefix + 1` by at least `2^-52`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

noncomputable section

/-- What the caller of `compare` guarantees for the bucket `b`, the exact exponent `u` and
the floating-point data `d`. -/
structure ScalarFilter (b : ℕ) (u : ℝ) (d : FilterData) : Prop where
  /-- The lower bound of the exponent is nonnegative. -/
  lo_nonneg : 0 ≤ d.lo
  /-- The interval contains the exact exponent. -/
  lo_le : d.lo ≤ u
  /-- The interval contains the exact exponent. -/
  le_hi : u ≤ d.hi
  /-- The interval is narrow unless the candidate is rejected outright. -/
  width : d.lo < 64 → d.hi - d.lo ≤ 1 / 2 ^ 40
  /-- Below the saturation point the two doubles come from the directed evaluation. -/
  run : d.hi < 64 → FastExp d.lo d.hi d.l d.h
  /-- The bucket is inside the window. -/
  bucket : b < 16
  /-- The bucket factor does not saturate the acceptance probability. -/
  small : 2 ^ b * Real.exp (-Real.pi * u) ≤ 1
  /-- The scaled lower bound is a double. At or above one it is a multiple of `2^-52`. -/
  grid : d.hi < 64 → 1 ≤ d.l * 2 ^ (26 + b) → ∃ m : ℕ, d.l * 2 ^ (26 + b) = m / 2 ^ 52

/-- A coarse bound for the saturation corner. -/
private theorem exp_small {u : ℝ} (hu : 63 ≤ u) : Real.exp (-Real.pi * u) ≤ 1 / 2 ^ 189 := by
  have h3 := Real.pi_gt_three
  have h1 : -Real.pi * u ≤ (189 : ℕ) * (-1 : ℝ) := by push_cast; nlinarith
  refine (Real.exp_le_exp.mpr h1).trans ?_
  rw [Real.exp_nat_mul]
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc Real.exp (-1) ^ 189 ≤ (1 / 2 : ℝ) ^ 189 := pow_le_pow_left₀ (Real.exp_pos _).le h2 _
    _ = 1 / 2 ^ 189 := by rw [one_div_pow]

/-- A decided prefix test returns the result of the full 192-bit comparison. -/
theorem ScalarFilter.exact {b : ℕ} {u : ℝ} {d : FilterData} (h : ScalarFilter b u d)
    (c : ComparisonCoin) (r : Bool) (he : d.test b (highBits c) = some r) :
    r = decide (c.val < cutoff piUp ⌊2 ^ 224 * u⌋₊ b) := by
  have hu : 0 ≤ u := h.lo_nonneg.trans h.lo_le
  have hp : 0 ≤ 2 ^ 224 * u := by positivity
  have hzero : 64 ≤ u → cutoff piUp ⌊2 ^ 224 * u⌋₊ b = 0 := by
    intro h64
    unfold cutoff
    refine ite_eq_left_of_eq_true _ _ (eq_true (Nat.le_floor ?_))
    push_cast
    nlinarith
  have bound := cutoff_bound piUp_bounds h.bucket ⟨Nat.floor_le hp, Nat.lt_floor_add_one _⟩
  rw [min_eq_right h.small] at bound
  have small := h.small
  have e_eq : -Real.pi * u = -(Real.pi * u) := neg_mul _ _
  have hc := highBits_bounds c
  have hbucket := h.bucket
  generalize cutoff piUp ⌊2 ^ 224 * u⌋₊ b = T at hzero bound ⊢
  have hE := Real.exp_pos (-Real.pi * u)
  have hK0 : (0 : ℝ) < 2 ^ b := by positivity
  unfold FilterData.test at he
  by_cases h1 : b = 16 ∨ 64 ≤ d.lo
  · simp only [h1, ↓reduceIte] at he
    obtain rfl := Option.some.inj he
    have h64 : 64 ≤ u := by
      rcases h1 with h1 | h1
      · omega
      · exact h1.trans h.lo_le
    rw [hzero h64]
    simp
  simp only [h1, ↓reduceIte] at he
  have hlo : d.lo < 64 := by
    by_contra hn
    exact h1 (Or.inr (not_lt.mp hn))
  by_cases h2 : 64 ≤ d.hi
  · simp only [h2, ↓reduceIte] at he
    by_cases h0 : (highBits c).val = 0
    · simp only [h0, ↓reduceIte] at he
      cases he
    simp only [h0, ↓reduceIte] at he
    obtain rfl := Option.some.inj he
    have hw := h.width hlo
    have h63 : 63 ≤ u := by linarith [h.lo_le]
    have hexp := exp_small h63
    have hK : (2 : ℝ) ^ b ≤ 2 ^ 15 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : 2 ^ b * Real.exp (-Real.pi * u) ≤ 2 ^ 15 * (1 / 2 ^ 189) :=
      mul_le_mul hK hexp hE.le (by positivity)
    have hp1 : (1 : ℝ) ≤ (highBits c).val := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hTc : (T : ℝ) ≤ c.val := by
      have a1 : (T : ℝ) / 2 ^ 192 ≤ 1 / 2 ^ 26 := by
        refine (bound.1.trans hprod).trans ?_
        norm_num
      have a2 : (1 : ℝ) / 2 ^ 26 ≤ c.val / 2 ^ 192 :=
        (div_le_div_of_nonneg_right hp1 (by positivity)).trans hc.1
      have a3 := a1.trans a2
      rwa [div_le_div_iff_of_pos_right (by positivity)] at a3
    have : T ≤ c.val := by exact_mod_cast hTc
    simp [this]
  simp only [h2, ↓reduceIte] at he
  have hhi : d.hi < 64 := not_le.mp h2
  have enc := FastExp.encloses h.lo_nonneg h.lo_le h.le_hi hhi.le (h.run hhi)
  rw [← e_eq] at enc
  have hS : (2 : ℝ) ^ (26 + b) = 2 ^ 26 * 2 ^ b := pow_add _ _ _
  by_cases h3 : d.h * 2 ^ (26 + b) ≤ ((highBits c).val : ℝ)
  · simp only [h3, ↓reduceIte] at he
    obtain rfl := Option.some.inj he
    have a1 : 2 ^ b * Real.exp (-Real.pi * u) ≤ 2 ^ b * d.h :=
      mul_le_mul_of_nonneg_left enc.2.2 hK0.le
    have a2 : 2 ^ b * d.h ≤ ((highBits c).val : ℝ) / 2 ^ 26 := by
      rw [le_div_iff₀ (by positivity)]
      rw [hS] at h3
      linarith
    have a3 := ((bound.1.trans a1).trans a2).trans hc.1
    rw [div_le_div_iff_of_pos_right (by positivity)] at a3
    have : T ≤ c.val := by exact_mod_cast a3
    simp [this]
  simp only [h3, ↓reduceIte] at he
  by_cases h4 : ((highBits c).val : ℝ) + 1 < d.l * 2 ^ (26 + b)
  · simp only [h4, ↓reduceIte] at he
    obtain rfl := Option.some.inj he
    have hp0 : (0 : ℝ) ≤ (highBits c).val := Nat.cast_nonneg _
    obtain ⟨m, hm⟩ := h.grid hhi (by linarith)
    have g1 : (((highBits c).val + 1) * 2 ^ 52 : ℝ) < m := by
      rw [hm, lt_div_iff₀ (by positivity)] at h4
      exact h4
    have g2 : ((highBits c).val + 1) * 2 ^ 52 < m := by exact_mod_cast g1
    have g3 : (((highBits c).val + 1) * 2 ^ 52 + 1 : ℝ) ≤ m := by
      exact_mod_cast Nat.succ_le_of_lt g2
    have g4 : ((highBits c).val : ℝ) + 1 + 1 / 2 ^ 52 ≤ d.l * 2 ^ (26 + b) := by
      rw [hm, le_div_iff₀ (by positivity)]
      linarith
    have a1 : 2 ^ b * d.l ≤ 2 ^ b * Real.exp (-Real.pi * u) :=
      mul_le_mul_of_nonneg_left enc.2.1 hK0.le
    have a2 : (((highBits c).val : ℝ) + 1) / 2 ^ 26 + 1 / 2 ^ 78 ≤ 2 ^ b * d.l := by
      rw [hS] at g4
      have : (((highBits c).val : ℝ) + 1) / 2 ^ 26 + 1 / 2 ^ 78 =
          (((highBits c).val : ℝ) + 1 + 1 / 2 ^ 52) / 2 ^ 26 := by ring
      rw [this, div_le_iff₀ (by positivity)]
      linarith
    have a3 : (c.val : ℝ) / 2 ^ 192 < (T : ℝ) / 2 ^ 192 := by
      have : (1 : ℝ) / 2 ^ 190 < 1 / 2 ^ 78 := by norm_num
      linarith [hc.2, bound.2]
    rw [div_lt_div_iff_of_pos_right (by positivity)] at a3
    have : c.val < T := by exact_mod_cast a3
    simp [this]
  simp only [h4, ↓reduceIte] at he
  cases he

/-- The prefix test leaves at most 256 of the `2^26` prefixes undecided. -/
theorem ScalarFilter.sparse {b : ℕ} {u : ℝ} {d : FilterData} (h : ScalarFilter b u d) :
    (Finset.univ.filter fun p : PrefixBits ↦ d.test b p = none).card ≤ 256 := by
  have key : ∃ k : ℕ, ∀ p : PrefixBits, d.test b p = none → k ≤ p.val ∧ p.val ≤ k + 255 := by
    by_cases h1 : b = 16 ∨ 64 ≤ d.lo
    · refine ⟨0, fun p hp ↦ ?_⟩
      rw [FilterData.test] at hp
      simp only [h1, ↓reduceIte] at hp
      cases hp
    have hlo : d.lo < 64 := by
      by_contra hn
      exact h1 (Or.inr (not_lt.mp hn))
    by_cases h2 : 64 ≤ d.hi
    · refine ⟨0, fun p hp ↦ ?_⟩
      by_cases h0 : p.val = 0
      · omega
      · rw [FilterData.test] at hp
        simp only [h1, h2, h0, ↓reduceIte] at hp
        cases hp
    have hhi : d.hi < 64 := not_le.mp h2
    have enc := FastExp.encloses h.lo_nonneg h.lo_le h.le_hi hhi.le (h.run hhi)
    have nar := FastExp.narrow h.lo_nonneg (h.lo_le.trans h.le_hi) hhi.le (h.width hlo)
      (h.run hhi)
    have small := h.small
    rw [neg_mul] at small
    have hK0 : (0 : ℝ) < 2 ^ b := by positivity
    have hS : (2 : ℝ) ^ (26 + b) = 2 ^ 26 * 2 ^ b := pow_add _ _ _
    have hx0 : 0 ≤ d.l * 2 ^ (26 + b) := mul_nonneg enc.1.le (by positivity)
    have hx1 : d.l * 2 ^ (26 + b) ≤ 2 ^ 26 := by
      have : 2 ^ b * d.l ≤ 2 ^ b * Real.exp (-(Real.pi * u)) :=
        mul_le_mul_of_nonneg_left enc.2.1 hK0.le
      rw [hS]
      linarith
    have hy : d.h * 2 ^ (26 + b) ≤ (1 + 1 / 2 ^ 19) * (d.l * 2 ^ (26 + b)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right nar (by positivity)
    refine ⟨⌊d.l * 2 ^ (26 + b)⌋₊ - 1, fun p hp ↦ ?_⟩
    rw [FilterData.test] at hp
    simp only [h1, h2, ↓reduceIte] at hp
    by_cases h3 : d.h * 2 ^ (26 + b) ≤ (p.val : ℝ)
    · simp only [h3, ↓reduceIte] at hp
      cases hp
    by_cases h4 : (p.val : ℝ) + 1 < d.l * 2 ^ (26 + b)
    · simp only [h3, h4, ↓reduceIte] at hp
      cases hp
    have h3' : (p.val : ℝ) < d.h * 2 ^ (26 + b) := not_le.mp h3
    have h4' : d.l * 2 ^ (26 + b) ≤ (p.val : ℝ) + 1 := not_lt.mp h4
    have f1 : ⌊d.l * 2 ^ (26 + b)⌋₊ ≤ p.val + 1 := by
      have : ((⌊d.l * 2 ^ (26 + b)⌋₊ : ℕ) : ℝ) ≤ ((p.val + 1 : ℕ) : ℝ) := by
        push_cast
        exact (Nat.floor_le hx0).trans h4'
      exact_mod_cast this
    have f2 : p.val < ⌊d.l * 2 ^ (26 + b)⌋₊ + 129 := by
      have : ((p.val : ℕ) : ℝ) < ((⌊d.l * 2 ^ (26 + b)⌋₊ + 129 : ℕ) : ℝ) := by
        push_cast
        have := Nat.lt_floor_add_one (d.l * 2 ^ (26 + b))
        linarith
      exact_mod_cast this
    omega
  obtain ⟨k, hk⟩ := key
  calc (Finset.univ.filter fun p : PrefixBits ↦ d.test b p = none).card
      ≤ (Finset.Icc k (k + 255)).card :=
        Finset.card_le_card_of_injOn (fun p ↦ p.val)
          (fun p hp ↦ Finset.mem_coe.mpr
            (Finset.mem_Icc.mpr (hk p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)))
          (fun _ _ _ _ e ↦ Fin.ext e)
    _ = 256 := by rw [Nat.card_Icc]; omega

end
end SigabaNeo.Lattices.GPU.Trapdoor

import SigabaNeoStd.Lattices.Trapdoor.MP12.Retry

/-!
# Acceptance coins from a uniform 192-bit draw

The adaptive private-key MP12 sampler decides each acceptance test by comparing
a uniform 192-bit integer `c` with an approximation of the acceptance
probability `p`. The comparison need not be monotone in `c`: it only has to
answer `true` when `c / 2^192` is clearly below `p` and `false` when it is
clearly above. `coin_close` shows that such a decision is within `1 / 2^188` of
the exact coin `Retry.flip p`.

The proof counts the accepting draws. They lie in the initial segment
`c ≤ ⌊p * 2^192⌋`, and the rejecting draws lie in the final segment
`⌊p * 2^192⌋ ≤ c + 8`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open SigabaNeo.Lattices.Trapdoor.MP12 Cslib Cslib.Probability
open scoped ENNReal
noncomputable section

/-- The probability that a uniform draw from `Fin N` is mapped to `b`. -/
theorem uniform_map_apply (N : ℕ) [NeZero N] (f : Fin N → Bool) (b : Bool) :
    (PMF.uniformOfFintype (Fin N)).map f b =
      ENNReal.ofReal (((Finset.univ.filter fun c ↦ f c = b).card : ℝ) / N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 3
  ext c
  simp [eq_comm]

/-- A decision on a uniform draw from `Fin N` that accepts only below `p * N`
and rejects only above `p * N - 8` is within `10 / N` of the exact coin. -/
theorem coin_close_of_window (N : ℕ) [NeZero N] (f : Fin N → Bool) {p : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (yes : ∀ c, f c = true → (c.val : ℝ) ≤ p * N)
    (no : ∀ c, f c = false → p * N ≤ (c.val : ℝ) + 8) :
    CloseTo ((PMF.uniformOfFintype (Fin N)).map f)
      (Retry.flip (ENNReal.ofReal p) (ENNReal.ofReal_le_one.mpr hp1))
      (ENNReal.ofReal (10 / N)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hpN : 0 ≤ p * N := mul_nonneg hp hN.le
  set k : ℕ := ⌊p * N⌋₊ with hk
  have hkN : k ≤ N := by
    have : (k : ℝ) ≤ N := (Nat.floor_le hpN).trans (by nlinarith)
    exact_mod_cast this
  have hklt : p * N < k + 1 := Nat.lt_floor_add_one _
  -- The accepting draws lie in the initial segment `c ≤ k`.
  have hT : (Finset.univ.filter fun c ↦ f c = true).card ≤ k + 1 := by
    rw [← Finset.card_range (k + 1)]
    refine Finset.card_le_card_of_injOn Fin.val (fun c hc ↦ ?_) Fin.val_injective.injOn
    have hc' : f c = true := by simpa using hc
    have : c.val ≤ k := Nat.le_floor (yes c hc')
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  -- The rejecting draws lie in the final segment `k ≤ c + 8`.
  have hF : (Finset.univ.filter fun c ↦ f c = false).card ≤ N - k + 8 := by
    rw [← Finset.card_range (N - k + 8)]
    refine Finset.card_le_card_of_injOn (fun c : Fin N ↦ N - 1 - c.val) (fun c hc ↦ ?_) ?_
    · have hc' : f c = false := by simpa using hc
      have h1 : (k : ℝ) ≤ (c.val : ℝ) + 8 := (Nat.floor_le hpN).trans (no c hc')
      have h2 : k ≤ c.val + 8 := by exact_mod_cast h1
      have := c.isLt
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro a _ b _ hab
      have ha := a.isLt
      have hb := b.isLt
      simp only at hab
      exact Fin.ext (by omega)
  have ht : (PMF.uniformOfFintype (Fin N)).map f true ≤
      ENNReal.ofReal p + ENNReal.ofReal (1 / N) := by
    rw [uniform_map_apply, ← ENNReal.ofReal_add hp (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : ((Finset.univ.filter fun c ↦ f c = true).card : ℝ) ≤ k + 1 := by
      exact_mod_cast hT
    rw [div_le_iff₀ hN, add_mul, one_div, inv_mul_cancel₀ hN.ne']
    linarith [Nat.floor_le hpN]
  have hf : (PMF.uniformOfFintype (Fin N)).map f false ≤
      (1 - ENNReal.ofReal p) + ENNReal.ofReal (9 / N) := by
    rw [uniform_map_apply, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp,
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : ((Finset.univ.filter fun c ↦ f c = false).card : ℝ) ≤ (N : ℝ) - k + 8 := by
      have : ((Finset.univ.filter fun c ↦ f c = false).card : ℝ) ≤ ((N - k + 8 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hF
      rwa [Nat.cast_add, Nat.cast_sub hkN, Nat.cast_ofNat] at this
    rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
    linarith
  have hε : ENNReal.ofReal (10 / N) = ENNReal.ofReal (1 / N) + ENNReal.ofReal (9 / N) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro E
  rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype, Fintype.sum_bool,
    Fintype.sum_bool, hε]
  have h1 : E.indicator (⇑((PMF.uniformOfFintype (Fin N)).map f)) true ≤
      E.indicator (⇑(Retry.flip (ENNReal.ofReal p) (ENNReal.ofReal_le_one.mpr hp1))) true +
        ENNReal.ofReal (1 / N) := by
    by_cases h : true ∈ E
    · simpa [Set.indicator_of_mem h] using ht
    · simp [Set.indicator_of_notMem h]
  have h2 : E.indicator (⇑((PMF.uniformOfFintype (Fin N)).map f)) false ≤
      E.indicator (⇑(Retry.flip (ENNReal.ofReal p) (ENNReal.ofReal_le_one.mpr hp1))) false +
        ENNReal.ofReal (9 / N) := by
    by_cases h : false ∈ E
    · simpa [Set.indicator_of_mem h] using hf
    · simp [Set.indicator_of_notMem h]
  calc _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-- A decision on a uniform 192-bit draw that accepts only below `p` and rejects
only above `p - 1 / 2^189` is within `1 / 2^188` of the exact coin. The decision
need not be monotone in the draw. -/
theorem coin_close (f : Fin (2^192) → Bool) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (yes : ∀ c, f c = true → (c.val : ℝ) / 2^192 ≤ p)
    (no : ∀ c, f c = false → p ≤ (c.val : ℝ) / 2^192 + 1 / 2^189) :
    CloseTo ((PMF.uniformOfFintype (Fin (2^192))).map f)
      (Retry.flip (ENNReal.ofReal p) (ENNReal.ofReal_le_one.mpr hp1)) (1 / 2^188) := by
  have hc : ((2^192 : ℕ) : ℝ) = 2^192 := by norm_num
  have hpos : (0 : ℝ) < 2^192 := by positivity
  refine (coin_close_of_window (2^192) f hp hp1 (fun c h ↦ ?_) (fun c h ↦ ?_)).mono ?_
  · rw [hc]
    exact (div_le_iff₀ hpos).mp (yes c h)
  · rw [hc]
    have h1 := mul_le_mul_of_nonneg_right (no c h) hpos.le
    have h2 : ((c.val : ℝ) / 2^192 + 1 / 2^189) * 2^192 = (c.val : ℝ) + 8 := by
      rw [add_mul, div_mul_cancel₀ _ hpos.ne']
      norm_num
    linarith
  · rw [hc]
    have h : (1 : ℝ≥0∞) / 2^188 = ENNReal.ofReal (1 / 2^188) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end

end SigabaNeo.Lattices.GPU.Trapdoor

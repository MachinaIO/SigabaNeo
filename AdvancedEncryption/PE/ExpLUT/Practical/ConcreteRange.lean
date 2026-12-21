import PE.ExpLUT.Practical.BlockSampler

/-!
# Integer ranges in the one-row preimage sampler

Use the actual block CDT, including the empty trailing bin, and bound every
successful draw irrespective of the random tape. The bounds for SampleG are
per tower and coefficient. The lift accepts any prefix of a signed convolution,
so the result also applies before the last negacyclic term is added.
-/

namespace AdvancedEncryption.ExpLUT.Practical.ConcreteRange
open BlockSampler BlockSampler.IntegerTable PreimageSampling SpectralSampler
noncomputable section

variable (A : Parameters)

private theorem bin_range (h : Valid A) (u : Fin (2^64)) :
    let i := (table A h).bins.weights.findBin 64 u
    0 ≤ i ∧ i < 2 * (half A : ℤ) := by
  let w := (table A h).bins.weights
  let t := w.ranked 64
  let i := t.lookup u
  have hm : i ∈ t.hits u := Finset.min'_mem _ _
  have hj := (Finset.mem_filter.mp hm).1
  obtain ⟨hl, hr⟩ := (w.lookup_rank 64 u i hj).mp rfl
  rw [w.cumulative_succ i hj] at hr
  have hn : i ≠ 2 * (half A : ℤ) := by
    intro hi
    have hz : w.w i = 0 := by change bin A i = 0; simp [bin, hi]
    rw [hz, add_zero] at hr
    omega
  dsimp only
  rw [CDT.Weights.findBin_eq]
  change 0 ≤ i ∧ i < 2 * (half A : ℤ)
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
  change (half A : ℤ) - half A ≤ i at h₁
  change i ≤ (half A : ℤ) + half A at h₂
  omega

/-- Cumulative sums and every 64-bit rank fit in the two-word accumulator. -/
theorem table_range (h : Valid A) (u : Fin (2^64)) (z : ℤ) :
    let w := (table A h).bins.weights
    2 * half A ≤ 192 ∧ w.cumulative z ≤ w.total ∧
    u.val * w.total / 2^64 < w.total ∧ w.total < 2^72 := by
  let w := (table A h).bins.weights
  have hc : 2 * half A ≤ 192 := by unfold half; split <;> omega
  refine ⟨hc, Finset.sum_le_sum (fun i _ => ?_), ?_, ?_⟩
  · split <;> simp
  · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64), mul_comm w.total]
    exact Nat.mul_lt_mul_of_pos_right u.isLt w.pos
  · have hh := Finset.sum_le_card_nsmul
      (Finset.Icc ((half A : ℤ) - half A) ((half A : ℤ) + half A)) w.w unit
      (fun i _ => by
        change bin A i ≤ unit
        unfold bin
        dsimp only
        split
        · exact Nat.zero_le _
        · exact (weight_bound A _).le)
    rw [Int.card_Icc, smul_eq_mul] at hh
    change w.total < 2^72
    apply hh.trans_lt
    unfold unit
    omega

private theorem successful {z : ℤ} (h : Valid A)
    (hz : some z ∈ (draw (table A h)).support) :
    ∃ u, CDT.Block.attempt (table A h).bins 64 u = some z := by
  change some z ∈ (CDT.Block.retry _ 64 128).support at hz
  generalize (128 : ℕ) = r at hz
  induction r with
  | zero => simp [CDT.Block.retry] at hz
  | succ r ih =>
    rw [CDT.Block.retry, PMF.mem_support_bind_iff] at hz
    obtain ⟨_ | y, hy, he⟩ := hz
    · exact ih he
    · simp only [PMF.mem_support_pure_iff, Option.some.injEq] at he
      obtain ⟨u, _, hu⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact ⟨u, he.symm ▸ hu⟩

/-- A successful output deviates from the floor by at most one half-table. -/
theorem draw_radius (h : Valid A) {z : ℤ} (hz : some z ∈ (draw (table A h)).support) :
    |z - A.center / (unit : ℤ)| ≤ (half A : ℤ) * (↑(2 ^ shift A : ℕ) : ℤ) := by
  obtain ⟨u, hu⟩ := successful A h hz
  let i := (table A h).bins.weights.findBin 64 u.1
  let s := 2 ^ shift A
  have hs : 0 < s := by unfold s; positivity
  have hb : 0 ≤ i ∧ i < 2 * (half A : ℤ) := bin_range A h u.1
  have hl := mul_nonneg (show 0 ≤ i / 2 by omega) (show (0 : ℤ) ≤ s by omega)
  have hr := mul_le_mul_of_nonneg_right (show i / 2 + 1 ≤ (half A : ℤ) by omega)
    (show (0 : ℤ) ≤ s by omega)
  rw [add_mul, one_mul] at hr
  have hm := Nat.mod_lt u.2.1.val hs
  unfold CDT.Block.attempt at hu
  dsimp only at hu
  obtain ⟨_, hu⟩ | ⟨_, hu⟩ := ite_eq_iff.mp hu
  · apply Option.some.inj at hu
    change (if i % 2 = 0 then A.center / (unit : ℤ) -
      (i / 2 * (s : ℤ) + (u.2.1.val % s : ℕ)) else A.center / (unit : ℤ) + 1 +
      (i / 2 * (s : ℤ) + (u.2.1.val % s : ℕ))) = z at hu
    change |z - A.center / (unit : ℤ)| ≤ (half A : ℤ) * (s : ℤ)
    rw [abs_le]
    split at hu <;> omega
  · contradiction

/-- Signed conversion, including the extra unit on the upper half-line. -/
theorem draw_range (h : Valid A) {z : ℤ}
    (hc : |A.center| < 2^60 * (unit : ℤ)) (hs : A.sigma < 2^54 * unit)
    (hz : some z ∈ (draw (table A h)).support) : |z| < 2^61 := by
  have hr := draw_radius A h hz
  have hm : (half A : ℤ) * (↑(2 ^ shift A : ℕ) : ℤ) ≤ 24 * 2^54 := by
    unfold half shift
    split
    · simp only [pow_zero, Nat.cast_one, mul_one]; omega
    · have ht := Nat.log2_self_le (show A.sigma / unit ≠ 0 by omega)
      unfold unit at *
      omega
  rw [abs_lt] at hc ⊢
  rw [abs_le] at hr
  unfold unit at *
  omega

/-- White grid samples before the multiplication by 2⁻⁴⁸. -/
theorem seed_range (w : Factors) (h : Valid (seedParams w)) {z : ℤ}
    (hz : some z ∈ (draw (table (seedParams w) h)).support) :
    |z| ≤ 24 * 2^48 := by
  have hr := draw_radius _ h hz
  have e : half (seedParams w) = 24 := by norm_num [half, seedParams, unit]
  have s : shift (seedParams w) = 48 := by
    rw [shift, show (seedParams w).sigma / unit = 2^48 by norm_num [seedParams, unit],
      ite_eq_right (by decide), Nat.log2_two_pow]
  rw [e, s] at hr
  simpa [seedParams, unit] using hr

/-- The narrow CDT supplies a uniform bound even for negative shifted centers. -/
theorem narrow (h : Valid A) {z : ℤ} (hs : A.sigma < 8 * unit)
    (hz : some z ∈ (draw (table A h)).support) :
    |z * (unit : ℤ) - A.center| ≤ 97 * (unit : ℤ) := by
  have hr := draw_radius A h hz
  have h8 : A.sigma / unit < 8 := by unfold unit at *; omega
  simp only [half, shift, h8, ite_true, pow_zero, Nat.cast_one, mul_one, abs_le] at hr
  rw [abs_le]
  unfold unit at *
  omega


private def normRaw (p : Params) (i : ℕ) := FixedPoint.sqrtRaw 64 (GPV.normSq p i * unit)

private theorem mul_raw {s n a b c d : ℕ}
    (hs : a * unit ≤ s ∧ s ≤ b * unit) (hn : c * unit ≤ n ∧ n ≤ d * unit) :
    a*c * unit ≤ s*n/unit ∧ s*n/unit ≤ b*d * unit := by
  have hp : 0 < unit := by unfold unit; positivity
  constructor
  · rw [Nat.le_div_iff_mul_le hp, show a*c*unit*unit = a*unit*(c*unit) by ring]
    exact Nat.mul_le_mul hs.1 hn.1
  · apply Nat.div_le_of_le_mul
    rw [show unit * (b * d * unit) = b * unit * (d * unit) by ring]
    exact Nat.mul_le_mul hs.2 hn.2

private theorem norm_small :
    unit ≤ normRaw smallNoisy 0 ∧ normRaw smallNoisy 0 ≤ unit ∧
    1024*unit ≤ normRaw smallNoisy 1 ∧ normRaw smallNoisy 1 ≤ 1025*unit ∧
    1048576*unit ≤ normRaw smallNoisy 2 ∧ normRaw smallNoisy 2 ≤ 1048577*unit := by
  unfold normRaw FixedPoint.sqrtRaw
  simp only [FixedPoint.isqrt_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rw [Nat.le_sqrt] | rw [← Nat.lt_succ_iff, Nat.sqrt_lt]
  all_goals norm_num [GPV.normSq, Finset.sum_range_succ, unit, smallNoisy, small]

private theorem norm_calendar :
    unit ≤ normRaw calendar 0 ∧ normRaw calendar 0 ≤ unit ∧
    4096*unit ≤ normRaw calendar 1 ∧ normRaw calendar 1 ≤ 4097*unit := by
  unfold normRaw FixedPoint.sqrtRaw
  simp only [FixedPoint.isqrt_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rw [Nat.le_sqrt] | rw [← Nat.lt_succ_iff, Nat.sqrt_lt]
  all_goals norm_num [GPV.normSq, Finset.sum_range_succ, unit, calendar]


/-- Q64.64 widths for the q towers, accounting for both truncations. -/
theorem small_widths (P : Profile smallNoisy)
    (hs : 4600 * unit ≤ ⌊(P.gadgetStd : ℝ) * unit⌋₊ ∧
      ⌊(P.gadgetStd : ℝ) * unit⌋₊ ≤ 4800 * unit)
    (e : GPV.Event smallNoisy) :
    unit ≤ gadgetSigma P e ∧ gadgetSigma P e < 8 * unit := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := norm_small
  have n₀ := mul_raw hs (c := 1) (d := 1) (n := normRaw smallNoisy 0) (by simpa using And.intro ha hb)
  have n₁ := mul_raw hs (And.intro hc hd)
  have n₂ := mul_raw hs (And.intro he hf)
  have hq : 1073000000 ≤ smallNoisy.qPrimes.get e.1 ∧ smallNoisy.qPrimes.get e.1 ≤ 2^30 := by
    have h : ∀ q ∈ smallNoisy.qPrimes, 1073000000 ≤ q ∧ q ≤ 2^30 := by decide
    exact h _ (List.get_mem _ _)
  have ht : e.2.2.val < 3 := e.2.2.isLt
  unfold gadgetSigma
  dsimp only
  rw [show smallNoisy.digitsPerLimb - 1 = 2 by rfl]
  rcases (show e.2.2.val = 0 ∨ e.2.2.val = 1 ∨ e.2.2.val = 2 by omega) with h | h | h
  · rw [h, ite_eq_left rfl, Nat.le_div_iff_mul_le (by omega),
      Nat.div_lt_iff_lt_mul (by omega)]
    unfold normRaw unit at *
    omega
  · have hp : 0 < normRaw smallNoisy 1 := by unfold unit at *; omega
    unfold normRaw at hp
    rw [h, ite_eq_right (by decide), Nat.le_div_iff_mul_le hp, Nat.div_lt_iff_lt_mul hp]
    simp only [Nat.reduceSub]
    unfold normRaw unit at *
    omega
  · have hp : 0 < normRaw smallNoisy 2 := by unfold unit at *; omega
    unfold normRaw at hp
    rw [h, ite_eq_right (by decide), Nat.le_div_iff_mul_le hp, Nat.div_lt_iff_lt_mul hp]
    simp only [Nat.reduceSub]
    unfold normRaw unit at *
    omega

/-- Q64.64 widths for the q towers, accounting for both truncations. -/
theorem calendar_widths (P : Profile calendar)
    (hs : 18000 * unit ≤ ⌊(P.gadgetStd : ℝ) * unit⌋₊ ∧
      ⌊(P.gadgetStd : ℝ) * unit⌋₊ ≤ 19000 * unit)
    (e : GPV.Event calendar) :
    unit ≤ gadgetSigma P e ∧ gadgetSigma P e < 8 * unit := by
  obtain ⟨ha, hb, hc, hd⟩ := norm_calendar
  have n₀ := mul_raw hs (c := 1) (d := 1) (n := normRaw calendar 0) (by simpa using And.intro ha hb)
  have n₁ := mul_raw hs (And.intro hc hd)
  have hq : 10000000 ≤ calendar.qPrimes.get e.1 ∧ calendar.qPrimes.get e.1 ≤ 2^24 := by
    have h : ∀ q ∈ calendar.qPrimes, 10000000 ≤ q ∧ q ≤ 2^24 := by decide
    exact h _ (List.get_mem _ _)
  have ht : e.2.2.val < 2 := e.2.2.isLt
  unfold gadgetSigma
  dsimp only
  rw [show calendar.digitsPerLimb - 1 = 1 by rfl]
  rcases (show e.2.2.val = 0 ∨ e.2.2.val = 1 by omega) with h | h
  · rw [h, ite_eq_left rfl, Nat.le_div_iff_mul_le (by omega),
      Nat.div_lt_iff_lt_mul (by omega)]
    unfold normRaw unit at *
    omega
  · have hp : 0 < normRaw calendar 1 := by unfold unit at *; omega
    unfold normRaw at hp
    rw [h, ite_eq_right (by decide), Nat.le_div_iff_mul_le hp, Nat.div_lt_iff_lt_mul hp]
    simp only [Nat.reduceSub]
    unfold normRaw unit at *
    omega

/-- Integer scalar error for any successful narrow draw centered on
the Q64.64 truncation of a rational number. -/
theorem conditional_error (h : Valid A) {z a b : ℤ}
    (hb : 0 < b) (hc : A.center = (a * (unit : ℤ)).tdiv b)
    (hs : A.sigma < 8 * unit) (hz : some z ∈ (draw (table A h)).support) :
    |z * b - a| ≤ 98 * b := by
  have hd := narrow A h hs hz
  have h₀ := Int.ediv_mul_le (a * (unit : ℤ)) hb.ne'
  have h₁ := Int.lt_ediv_add_one_mul_self (a * (unit : ℤ)) hb
  have hc' : |A.center * b - a * (unit : ℤ)| ≤ b := by
    rw [hc, Int.tdiv_eq_ediv, Int.sign_eq_one_of_pos hb, abs_le]
    rw [add_mul, one_mul] at h₁
    split <;> rw [add_mul] <;> simp only [zero_mul, one_mul] <;> omega
  rw [abs_le] at hd hc' ⊢
  have hu : (0 : ℤ) < unit := by unfold unit; positivity
  have hbu : b ≤ b * (unit : ℤ) := by exact le_mul_of_one_le_right hb.le (by omega)
  constructor
  · apply Int.le_of_mul_le_mul_right _ hu
    linarith only [mul_le_mul_of_nonneg_right hd.1 hb.le, hc'.1, hbu]
  · apply Int.le_of_mul_le_mul_right _ hu
    linarith only [mul_le_mul_of_nonneg_right hd.2 hb.le, hc'.2, hbu]

/-- Apply the scalar bound at a generated gadget draw with its actual
adaptive center. No independence of the prior transcript is required. -/
theorem generated_error {p : Params} (P : Profile p) (w : Factors)
    (h : Initialized P w) (v : Compact.R p) (e : GPV.Event p) (d : Draws p)
    {z a b : ℤ} (hb : 0 < b)
    (hc : GPV.center v 64 e d = (a * (unit : ℤ)).tdiv b)
    (hs : gadgetSigma P e < 8 * unit)
    (hz : some z ∈ (draw ((generated P w h).gadget v e d)).support) :
    |z * b - a| ≤ 98 * b :=
  conditional_error _ (h.gadget v e d) hb hc hs hz

/-- Products before the shifts in the table lookup and acceptance test.
The unshifted rank numerator may require more than two 64-bit words. -/
theorem table_products (h : Valid A) (u : Fin (2^64)) (i : ℤ) :
    let w := (table A h).bins.weights
    u.val * w.total < 2^136 ∧ w.w i * u.val < 2^128 := by
  have ht := (table_range A h u i).2.2.2
  have hw : (table A h).bins.weights.w i < 2^64 := by
    change bin A i < unit
    unfold bin
    dsimp only
    split
    · unfold unit; positivity
    · exact weight_bound _ _
  have hr := Nat.mul_lt_mul_of_lt_of_lt u.isLt ht
  have ha := Nat.mul_lt_mul_of_lt_of_lt hw u.isLt
  exact ⟨hr, ha⟩

/-- Per-scalar bounds use exact integer numerators before Q scaling.
The residual after each subtraction is controlled using the shifted
center, avoiding the growth from independently bounding both summands. -/
theorem small_digits {q v t a₂ a₁ : ℤ}
    (hq : 0 < q ∧ q < 2^30) (hv : 0 ≤ v ∧ v < q)
    (ht : |t*q - (-v)| ≤ 98*q)
    (h₂ : |a₂ * 1099512676353 - (v+t*q)*1048576| ≤ 98*1099512676353)
    (h₁ : |a₁ * 1048577 - (v+t*q-a₂*1048576)*1024| ≤ 98*1048577) :
    let x := v+t*q
    let y := x-a₂*1048576
    |t*q| < 2^37 ∧ |x| < 2^37 ∧ |x*1048576| < 2^57 ∧
    |a₂| ≤ 2^20 ∧ |a₂*1048576| < 2^40 ∧ |y| < 2^27 ∧
    |y*1024| < 2^37 ∧ |a₁| ≤ 2^20 ∧ |a₁*1024| < 2^30 ∧
    |y-a₁*1024| ≤ 2^20 := by
  simp only [abs_le, abs_lt] at *
  omega

theorem calendar_digits {q v t a₁ : ℤ}
    (hq : 0 < q ∧ q < 2^24) (hv : 0 ≤ v ∧ v < q)
    (ht : |t*q - (-v)| ≤ 98*q)
    (h₁ : |a₁ * 16777217 - (v+t*q)*4096| ≤ 98*16777217) :
    let x := v+t*q
    |t*q| < 2^31 ∧ |x| < 2^31 ∧ |x*4096| < 2^43 ∧
    |a₁| ≤ 2^20 ∧ |a₁*4096| < 2^32 ∧ |x-a₁*4096| ≤ 2^20 := by
  simp only [abs_le, abs_lt] at *
  omega

/-- No narrowing in the unsigned product or in the conditional reduction
of v ± r. Subtraction uses v + (q-r), including r = 0. -/
theorem syndrome {q a b v : ℕ} (hq : 0 < q ∧ q < 2^31)
    (ha : a < q) (hb : b < q) (hv : v < q) :
    let r := a*b % q
    a*b < 2^62 ∧ v+r < 2^32 ∧ v+(q-r) < 2^32 ∧
    ∀ x ∈ [v+r, v+(q-r)], (if x ≥ q then x-q else x) < q := by
  have hr := Nat.mod_lt (a*b) hq.1
  have hm := Nat.mul_lt_mul_of_lt_of_lt (ha.trans hq.2) (hb.trans hq.2)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨hm, by omega, by omega, ?_⟩
  intro x hx
  split <;> omega

/-- Every intermediate sum fits, including any prefix of the schoolbook
negacyclic product. Each index selects a signed trapdoor coefficient. -/
theorem lift_prefix {p : Params} (hp : p = smallNoisy ∨ p = calendar)
    (s : Finset (Fin p.tau × Fin p.n)) (T z : Fin p.tau × Fin p.n → ℤ) (b : ℤ)
    (hb : |b| < 2^61) (hT : ∀ i ∈ s, |T i| ≤ 2^20) (hz : ∀ i ∈ s, |z i| ≤ 2^20) :
    (∀ i ∈ s, |T i * z i| ≤ 2^40) ∧ |b + ∑ i ∈ s, T i * z i| < 2^63 := by
  have hc : s.card ≤ 2^20 := by
    apply (Finset.card_le_univ _).trans
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rcases hp with rfl | rfl <;> decide
  have hm (i) (hi : i ∈ s) : |T i * z i| ≤ 2^40 := by
    rw [abs_mul]
    exact mul_le_mul (hT i hi) (hz i hi) (abs_nonneg _) (by norm_num)
  refine ⟨hm, (abs_add_le _ _).trans_lt ?_⟩
  have ha := (Finset.abs_sum_le_sum_abs (fun i => T i * z i) s).trans
    (Finset.sum_le_card_nsmul _ _ _ hm)
  rw [nsmul_eq_mul] at ha
  omega

theorem lift_bottom (b z : ℤ) (hb : |b| < 2^61) (hz : |z| ≤ 2^20) :
    |b+z| < 2^63 := by
  apply (abs_add_le _ _).trans_lt
  omega

end
end AdvancedEncryption.ExpLUT.Practical.ConcreteRange


import SigabaNeo.Trusted.Size.Bound
import SigabaNeoStd.Circuit.Asymptotic.Order

/-!
# Leading bounds of exact resource expressions

The exact comparison sees every term and every integer rounding. Taking a
logarithmic leading term forgets the lower terms, so equality here makes
a weaker claim. A successful projection brackets the original expression
for every positive coefficient slack.
-/

namespace SigabaNeo.Circuit.Asymptotic

open Filter Topology

private theorem ratio_of_bounded_error {x y : ℕ → ℝ} (hy : Tendsto y atTop atTop) (C : ℝ)
    (h : ∀ᶠ k in atTop, y k - C ≤ x k ∧ x k ≤ y k + C) :
    Tendsto (fun k ↦ x k / y k) atTop (𝓝 1) := by
  have h0 := (tendsto_const_nhds (x := C)).div_atTop hy
  have h1 := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h1.sub h0)
    (by simpa using h1.add h0) ?_ ?_
  · filter_upwards [h, hy.eventually_gt_atTop 0] with k h hk
    simpa [sub_div, hk.ne'] using div_le_div_of_nonneg_right h.1 hk.le
  · filter_upwards [h, hy.eventually_gt_atTop 0] with k h hk
    simpa [add_div, hk.ne'] using div_le_div_of_nonneg_right h.2 hk.le

private theorem root_ratio (r : ℚ) (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ (Nat.nthRoot r.den (k ^ r.num.toNat) : ℝ) / (k : ℝ) ^ (r : ℝ))
      atTop (𝓝 1) := by
  have ht := (tendsto_rpow_atTop (by exact_mod_cast hr : (0 : ℝ) < r)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ratio_of_bounded_error (y := fun k ↦ (k : ℝ) ^ (r : ℝ)) ht 1
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have he : (r : ℝ) * (r.den : ℝ) = r.num.toNat := by
    have hf := congrArg (fun q : ℚ ↦ (q : ℝ)) (Axis.fraction r hr)
    simp only [Rat.cast_div, Rat.cast_natCast] at hf
    exact ((div_eq_iff hd).mp hf).symm
  refine Eventually.of_forall fun k ↦ ?_
  have hp : ((k : ℝ) ^ (r : ℝ)) ^ r.den = (k : ℝ) ^ r.num.toNat := by
    rw [← Real.rpow_mul_natCast (by positivity), he, Real.rpow_natCast]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply le_of_pow_le_pow_left₀ r.den_ne_zero (by positivity)
    rw [hp]
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one r.den_ne_zero (k ^ r.num.toNat)).le
  · apply le_add_of_le_of_nonneg _ zero_le_one
    apply le_of_pow_le_pow_left₀ r.den_ne_zero (by positivity)
    rw [hp]
    exact_mod_cast (Nat.pow_nthRoot_le (.inl r.den_ne_zero) (a := k ^ r.num.toNat))

private theorem logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

private theorem log_ratio :
    Tendsto (fun k : ℕ ↦ (Size.logK.evalK k : ℝ) / Real.logb 2 k) atTop (𝓝 1) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have ht := (Real.tendsto_logb_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ratio_of_bounded_error (y := fun k ↦ Real.logb 2 k) ht (Real.logb 2 4)
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [← logb_two_pow (Size.logK.evalK k)]
  constructor
  · apply le_trans (sub_le_self _ (Real.logb_nonneg hb (by norm_num)))
    apply Real.logb_le_logb_of_le hb hk'
    have h : k ≤ 2 ^ Size.logK.evalK k :=
      (Nat.le_add_right k 2).trans (Nat.le_pow_clog (by decide) (k + 2))
    exact_mod_cast h
  · rw [add_comm, ← Real.logb_mul (by norm_num : (4 : ℝ) ≠ 0) hk'.ne']
    apply Real.logb_le_logb_of_le hb (by positivity)
    exact_mod_cast logK_pow_le hk

private def Axis.project (a : Axis) (n : ℕ) : Option (Size .bound) :=
  if h : 0 < n then
    have hc : 0 < (n : ℚ) := by exact_mod_cast h
    match a with
    | .log => none
    | .index => some (.polynomial n hc)
    | .quasi => some (.exponential n 0 2 hc (Or.inr ⟨rfl, by decide⟩))
    | .power r hr => some (.exponential n r 0 hc (Or.inl hr))
  else none

private theorem Axis.project_sound {a : Axis} {n : ℕ} {t : Size .bound}
    (h : a.project n = some t) :
    t.c = n ∧ Tendsto (fun k ↦ Real.logb 2 (a.eval k) / t.scale k) atTop (𝓝 1) := by
  unfold project at h
  split at h
  · cases a with
    | log => cases h
    | index =>
      cases h
      refine ⟨rfl, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_gt_atTop 1] with k hk
      have hl := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hk : 1 < (k : ℝ))
      simp [eval, Size.scale, Size.polynomial, hl.ne']
    | quasi =>
      cases h
      refine ⟨rfl, ?_⟩
      simpa [eval, Size.scale, div_pow, logb_two_pow, Real.rpow_two] using log_ratio.pow 2
    | power r hr =>
      cases h
      refine ⟨rfl, ?_⟩
      simpa [eval, Size.scale, logb_two_pow] using root_ratio r hr
  · cases h

private theorem project_bounds {a : Axis} {n : ℕ} {t : Size .bound}
    (h : a.project n = some t) {f : ℕ → ℕ}
    (hf : ∀ m : ℕ, ∀ᶠ k in atTop, a.eval k ^ n ≤ f k ∧ f k ^ m ≤ a.eval k ^ (n * m + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, t.bound (-ε) k ≤ (f k : ℝ) ∧ (f k : ℝ) ≤ t.bound ε k := by
  obtain ⟨hc, hr⟩ := Axis.project_sound h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 < (m : ℝ) * ε := by
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    refine ⟨j + 1, ?_⟩
    rw [Nat.cast_add, Nat.cast_one, mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hj
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; linarith
  have lo := (hr.const_mul (n : ℝ)).eventually_const_lt
    (by linarith : (n : ℝ) + -ε < n * (1 : ℝ))
  have hi := (hr.const_mul ((n : ℝ) * m + 1)).eventually_lt_const
    (by linarith : ((n : ℝ) * m + 1) * 1 < (m : ℝ) * (n + ε))
  filter_upwards [hf m, a.eventually_pos, t.scale_pos, lo, hi] with k hf ha hs hlo hhi
  have ha' : 0 < (a.eval k : ℝ) := by exact_mod_cast ha
  have hb : (1 : ℝ) < 2 := by norm_num
  rw [← mul_div_assoc, lt_div_iff₀ hs] at hlo
  rw [← mul_div_assoc, div_lt_iff₀ hs] at hhi
  simp only [Size.bound, hc, Rat.cast_natCast]
  constructor
  · apply le_trans _ (show (a.eval k : ℝ) ^ n ≤ (f k : ℝ) by exact_mod_cast hf.1)
    rw [← Real.le_logb_iff_rpow_le hb (by positivity), Real.logb_pow]
    exact hlo.le
  · apply le_of_pow_le_pow_left₀ hm0 (by positivity)
    apply le_trans (show (f k : ℝ) ^ m ≤ (a.eval k : ℝ) ^ (n * m + 1) by exact_mod_cast hf.2)
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.logb_le_iff_le_rpow hb (by positivity),
      Real.logb_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    linarith

private def leading (xs : Normal) : Option (Size .bound) := do
  let term ← xs.head?
  let base ← (ofLex term).1.head?
  (ofLex base).1.project (ofLex base).2

private theorem leading_sound {xs : Normal} (hx : Valid xs) {t : Size .bound}
    (h : leading xs = some t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, t.bound (-ε) k ≤ (value k xs : ℝ) ∧ (value k xs : ℝ) ≤ t.bound ε k := by
  cases xs with
  | nil => cases h
  | cons u us =>
    obtain ⟨ys, c, rfl⟩ : ∃ ys c, u = toLex (ys, c) := ⟨(ofLex u).1, (ofLex u).2, rfl⟩
    cases ys with
    | nil => cases h
    | cons v vs =>
      obtain ⟨a, n, rfl⟩ : ∃ a n, v = toLex (a, n) := ⟨(ofLex v).1, (ofLex v).2, rfl⟩
      exact project_bounds (a := a) (n := n) h (leading_powers hx) hε

end SigabaNeo.Circuit.Asymptotic

namespace SigabaNeo.Size

open Circuit.Asymptotic Filter

/-- Take the leading term of log₂. Bound expressions are already in this form.
For integer expressions the result is partial. Constants, purely logarithmic
growth and unsupported formulas have no such certified leading term here. -/
def toBound? : {i : Kind} → Size i → Option (Size .bound)
  | .bound, t => some t
  | .exact, e => e.asymptoticKey.bind leading

@[simp] theorem toBound?_bound (t : Size .bound) : t.toBound? = some t := rfl

/-- Both sides of the estimate hold for the exact value, including all rounding. -/
theorem toBound?_sound {e : Size} {t : Size .bound} (h : e.toBound? = some t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, t.bound (-ε) k ≤ (e.evalK k : ℝ) ∧ (e.evalK k : ℝ) ≤ t.bound ε k := by
  obtain ⟨xs, hx, ht⟩ := Option.bind_eq_some_iff.mp
    (show e.asymptoticKey.bind leading = some t from h)
  obtain ⟨hv, he⟩ := asymptoticKey_sound hx
  simpa only [he] using leading_sound hv ht hε

/-- An eventual identity, such as a NAND certificate, transfers the cost bound. -/
theorem costLe_of_toBound? {f : ℕ → ℕ} {e : Size} {t : Size .bound}
    (hf : f =ᶠ[atTop] e.evalK) (h : e.toBound? = some t) : CostLe f t := by
  intro ε hε
  filter_upwards [hf, toBound?_sound h hε] with k hk ht
  rw [hk]
  exact ht.2

/-- Compare logarithmic leading terms across both interpretations.
Use `compareAsymptotic` to break ties between exact NAND formulas. -/
def compareGrowth {i j : Kind} (a : Size i) (b : Size j) : Option Ordering := do
  return compare (← a.toBound?) (← b.toBound?)

theorem compareGrowth_eq_some_iff {i j : Kind} {a : Size i} {b : Size j} {o : Ordering} :
    a.compareGrowth b = some o ↔
      ∃ s t, a.toBound? = some s ∧ b.toBound? = some t ∧ compare s t = o := by
  simp only [compareGrowth, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨s, hs, t, ht, ho⟩ ↦ ⟨s, t, hs, ht, ho⟩,
    fun ⟨s, t, hs, ht, ho⟩ ↦ ⟨s, hs, t, ht, ho⟩⟩

/-- Strict separation of the leading terms implies strict eventual separation of
the full integer expressions. Equality of leading terms alone permits lower-order differences. -/
theorem compareGrowth_lt {a b : Size} (h : a.compareGrowth b = some .lt) :
    ∀ᶠ k in atTop, a.evalK k < b.evalK k := by
  obtain ⟨s, t, ha, hb, ho⟩ := compareGrowth_eq_some_iff.mp h
  obtain ⟨δ, η, hδ, hη, _, hst⟩ := separates (compare_lt_iff_lt.mp ho) zero_lt_one
  filter_upwards [toBound?_sound ha hδ, toBound?_sound hb hη, hst] with k h₁ h₂ h₃
  exact_mod_cast (h₁.2.trans_lt h₃).trans_le h₂.1

end SigabaNeo.Size

import SigabaNeoStd.Lattices.Gaussian.Facts

/-!
# Rejection law of the runtime discrete Gaussian

These are probabilities for independent draws with an extensible tape.
The fixed-budget CUDA interface additionally has an explicit failure result.
None of the identities below assume that a finite tape always suffices.
-/

namespace SigabaNeo.Lattices.GPU.Gaussian

open Finset
noncomputable section

/-- The probability of passing the first n independent continuation tests. -/
def reach (r : ℝ) (n : ℕ) := ∏ j ∈ range n, r / ((j : ℝ) + 1)

theorem reach_eq (r : ℝ) (n : ℕ) : reach r n = r ^ n / n.factorial := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach, prod_range_succ, ← reach, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, div_mul_div_comm, mul_comm (n.factorial : ℝ)]

/-- Exactly the even stopping lengths accept. This pairs consecutive
terms of the exponential series, with the first test numbered one. -/
theorem even_stops (r : ℝ) :
    HasSum (fun i : ℕ => reach r (2*i) * (1 - r / ((2*i : ℕ) + 1 : ℝ)))
      (Real.exp (-r)) := by
  let f := fun i : ℕ => (-r)^i / (i.factorial : ℝ)
  have h : HasSum f (Real.exp (-r)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he : Summable (fun i : ℕ => f (2*i)) :=
    h.summable.comp_injective (show Function.Injective (fun i : ℕ => 2*i) by
      intro i j hij; dsimp at hij; omega)
  have ho : Summable (fun i : ℕ => f (2*i+1)) :=
    h.summable.comp_injective (show Function.Injective (fun i : ℕ => 2*i+1) by
      intro i j hij; dsimp at hij; omega)
  have hp := he.hasSum.add ho.hasSum
  rw [tsum_even_add_odd (f := f) he ho, h.tsum_eq] at hp
  refine hp.congr_fun fun i => ?_
  dsimp [f]
  rw [reach_eq, pow_succ, (even_two_mul i).neg_pow, Nat.factorial_succ,
    Nat.cast_mul (2*i+1), Nat.cast_succ (2*i), div_mul_eq_div_div]
  ring

/-- Unit trials followed by one rational fractional trial. -/
def trial (r : ℝ) := ∑' i : ℕ, reach r (2*i) * (1 - r / ((2*i : ℕ) + 1 : ℝ))

def accept (a : ℝ) := trial 1 ^ ⌊a⌋₊ * trial (a - ⌊a⌋₊)

theorem accept_eq (a : ℝ) : accept a = Real.exp (-a) := by
  rw [accept, trial, trial, (even_stops _).tsum_eq, (even_stops _).tsum_eq,
      ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

def energy (σ : ℝ) (x : ℤ) := (x : ℝ)^2 / (2 * σ^2)

def width (σ : ℝ) := Real.sqrt (2 * Real.pi) * σ

theorem weight (σ : ℝ) (x : ℤ) : Real.exp (-energy σ x) = gw (width σ) x := by
  rw [gw, width, mul_pow, Real.sq_sqrt (by positivity), energy]
  congr 1
  have hp := Real.pi_pos
  by_cases hs : σ = 0
  · simp [hs]
  field_simp

/-- The quotient k is the number of successful unit trials used in the proposal.
It always leaves a nonnegative exponent for the acceptance coin. -/
theorem valid {σ : ℝ} (hs : 0 < σ) {t : ℕ} (ht : σ ≤ t) (x : ℤ) :
    0 ≤ energy σ x + 1 - (x.natAbs / t : ℕ) := by
  let k := x.natAbs / t
  have hk : (k : ℝ) * σ ≤ |(x : ℝ)| := by
    apply le_trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k))
    simpa only [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] using
      (Nat.cast_le (α := ℝ)).mpr (Nat.div_mul_le_self x.natAbs t)
  have h2 := pow_le_pow_left₀ (show 0 ≤ (k : ℝ) * σ by positivity) hk 2
  rw [sq_abs] at h2
  have h : (k : ℝ) - 1 ≤ energy σ x := by
    rw [energy, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (((k : ℝ) - 1)*σ), sq_nonneg σ]
  change 0 ≤ energy σ x + 1 - k
  linarith

/-- For a short interval the proposal is uniform over magnitudes and signs.
Otherwise it is geometric in the quotient and uniform in the remainder.
The sign is sampled once, with the negative representation of zero rejected. -/
def attempt (σ : ℝ) (t : ℕ) (box : Bool) (x : ℤ) : ℝ :=
  if box then accept (energy σ x) / (2*t)
  else
    let k := x.natAbs / t
    (1 - trial 1) * trial 1 ^ k / (2*t) * accept (energy σ x + 1 - k)

def factor (t : ℕ) (box : Bool) : ℝ :=
  if box then 1 / (2*t)
  else (1 - Real.exp (-1)) * Real.exp (-1) / (2*t)

theorem attempt_eq (σ : ℝ) (t : ℕ) (box : Bool) (x : ℤ) :
    attempt σ t box x = factor t box * gw (width σ) x := by
  rw [← weight]
  cases box
  · simp only [attempt, factor, Bool.false_eq_true, ite_false, accept_eq,
      show trial 1 = Real.exp (-1) from (even_stops 1).tsum_eq, ← Real.exp_nat_mul]
    have h : Real.exp ((x.natAbs / t : ℕ) * (-1 : ℝ)) *
        Real.exp (-(energy σ x + 1 - (x.natAbs / t : ℕ))) =
        Real.exp (-1) * Real.exp (-energy σ x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linear_combination (1 - Real.exp (-1)) / (2*t : ℝ) * h
  · simp only [attempt, factor, ite_true, accept_eq]
    ring

theorem factor_pos {t : ℕ} (ht : 0 < t) (box : Bool) : 0 < factor t box := by
  have h := Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)
  cases box <;> simp only [factor, Bool.false_eq_true, ite_true, ite_false] <;> positivity

def onSupport (S : Finset ℤ) (hs : S.Nonempty) (w : ℤ → ℝ) (pos : ∀ x, 0 < w x) : PMF S :=
  PMF.ofFintype (fun x => ENNReal.ofReal (w x / ∑ y : S, w y)) (by
    have : Nonempty S := hs.to_subtype
    have hsum : 0 < ∑ y : S, w y := Finset.sum_pos (fun y _ => pos y) univ_nonempty
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (x : S) _ => div_nonneg (pos x).le hsum.le),
        ← Finset.sum_div, div_self hsum.ne', ENNReal.ofReal_one])

theorem attempt_pos (σ : ℝ) {t : ℕ} (ht : 0 < t) (box : Bool) (x : ℤ) :
    0 < attempt σ t box x := by
  rw [attempt_eq]
  exact mul_pos (factor_pos ht box) (Real.exp_pos _)

/-- Normalize a single accepted proposal on the permitted outputs. The
support can represent a cutoff on magnitudes or on centered residues.
For a uniform box the support must be contained in that box. -/
theorem conditional (σ : ℝ) {t : ℕ} (ht : 0 < t) (box : Bool) (S : Finset ℤ) (hs : S.Nonempty) :
    onSupport S hs (attempt σ t box) (attempt_pos σ ht box) =
      onSupport S hs (gw (width σ)) (fun _ => Real.exp_pos _) := by
  ext x
  simp only [onSupport, PMF.ofFintype_apply]
  simp_rw [attempt_eq]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (factor_pos ht box).ne']

/-- The random choices that can yield a signed integer are unique. The
negative sign at zero is rejected, so it contributes no second preimage. -/
private def slot {S : Finset ℤ} {t : ℕ} (ht : 0 < t) (x : S) :
    Fin (S.sup Int.natAbs + 1) × Fin t × Bool :=
  (⟨x.val.natAbs / t, Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans
      (Finset.le_sup (f := Int.natAbs) x.property))⟩,
   ⟨x.val.natAbs % t, Nat.mod_lt _ ht⟩, decide (x.val < 0))

private theorem slot_injective {S : Finset ℤ} {t : ℕ} (ht : 0 < t) :
    Function.Injective (slot (S := S) ht) := by
  intro x y h
  have hq := congrArg (fun z => z.1.val) h
  have hr := congrArg (fun z => z.2.1.val) h
  have hs := congrArg (fun z => z.2.2) h
  change x.val.natAbs / t = y.val.natAbs / t at hq
  change x.val.natAbs % t = y.val.natAbs % t at hr
  change decide (x.val < 0) = decide (y.val < 0) at hs
  have he := Nat.mod_add_div x.val.natAbs t
  rw [hq, hr, Nat.mod_add_div] at he
  apply Subtype.ext
  simp only [decide_eq_decide] at hs
  omega

private def ratio (box : Bool) : ℝ := if box then 0 else Real.exp (-1)

private theorem ratio_bounds (box : Bool) : 0 ≤ ratio box ∧ ratio box < 1 := by
  cases box
  · exact ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  · exact ⟨le_rfl, zero_lt_one⟩

private theorem attempt_le {σ : ℝ} (hs : 0 < σ) {t : ℕ} (box : Bool)
    (x : ℤ) (hi : box = false → σ ≤ t) (lo : box = true → x.natAbs < t) :
    attempt σ t box x ≤ (1 - ratio box) * ratio box ^ (x.natAbs / t) / (2*t) := by
  cases box
  · have hp := (ratio_bounds false).2
    simp only [attempt, Bool.false_eq_true, ite_false, accept_eq,
      show trial 1 = ratio false from (even_stops 1).tsum_eq]
    apply mul_le_of_le_one_right
    · have := (ratio_bounds false).1
      have := sub_nonneg.mpr hp.le
      positivity
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (valid hs (hi rfl) x))
  · simp only [attempt, ite_true, accept_eq, ratio, Nat.div_eq_of_lt (lo rfl), pow_zero,
      sub_zero, one_mul]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold energy; positivity))) (by positivity)

/-- The total success mass is bounded by the mass of the disjoint
quotient, remainder and sign choices, before the acceptance coin. -/
theorem success_le_one {σ : ℝ} (hs : 0 < σ) {t : ℕ} (ht : 0 < t)
    (box : Bool) (S : Finset ℤ) (hi : box = false → σ ≤ t)
    (lo : box = true → ∀ x ∈ S, Int.natAbs x < t) :
    ∑ x : S, attempt σ t box x ≤ 1 := by
  let n := S.sup Int.natAbs + 1
  let q := ratio box
  let p := fun z : Fin n × Fin t × Bool => (1-q) * q ^ z.1.val / (2*t)
  have hq : 0 ≤ q := (ratio_bounds box).1
  have h1 : 0 ≤ 1 - q := sub_nonneg.mpr (ratio_bounds box).2.le
  calc
    _ ≤ ∑ x : S, p (slot ht x) :=
      Finset.sum_le_sum fun x _ => attempt_le hs box x (t := t) hi (fun h => lo h x x.property)
    _ = ∑ z ∈ univ.image (slot (S := S) ht), p z :=
      (Finset.sum_image (f := p) (slot_injective ht).injOn).symm
    _ ≤ ∑ z, p z := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => by dsimp [p]; positivity)
    _ = ∑ i : Fin n, (1-q) * q ^ i.val := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [p, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      have : (0 : ℝ) < t := by exact_mod_cast ht
      field_simp
    _ = 1 - q ^ n := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, mul_neg_geom_sum]
    _ ≤ 1 := sub_le_self _ (pow_nonneg hq _)

/-- Each summand is the mass of first accepting x after exactly i failed
independent proposals. The sum is the normalized Gaussian probability,
including the case where a successful proposal needs more random words
than the initial budget. A hard failure with no retry has a different law. -/
theorem first_success {σ : ℝ} (hs : 0 < σ) {t : ℕ} (ht : 0 < t)
    (box : Bool) (S : Finset ℤ) (hi : box = false → σ ≤ t)
    (lo : box = true → ∀ x ∈ S, Int.natAbs x < t) (x : S) :
    HasSum (fun i : ℕ => (1 - ∑ y : S, attempt σ t box y) ^ i * attempt σ t box x)
      (gw (width σ) x / ∑ y : S, gw (width σ) y) := by
  have h₀ : 0 < ∑ y : S, attempt σ t box y :=
    Finset.sum_pos (fun y _ => attempt_pos σ ht box y) ⟨x, mem_univ _⟩
  have h₁ := success_le_one hs ht box S hi lo
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr h₁) (sub_lt_self 1 h₀)).mul_right
    (attempt σ t box x)
  rw [sub_sub_cancel, inv_mul_eq_div] at h
  convert h using 1
  simp_rw [attempt_eq]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (factor_pos ht box).ne']

/-- Signed 64-bit outputs that satisfy the runtime magnitude bound.
A nonzero modulus enables the centered residue cutoff. -/
def support (bound modulus : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2^63)) (2^63-1)).filter fun x =>
    if modulus = 0 then x.natAbs ≤ bound
    else x.natAbs % modulus ≤ bound ∨ modulus - x.natAbs % modulus ≤ bound

theorem zero_mem (bound modulus : ℕ) : 0 ∈ support bound modulus := by
  simp only [support, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · norm_num
  · split <;> simp

/-- On signed words, any modulus at least 2^64 gives the ordinary
magnitude bound. The host can pass zero in its place, including for a
product of arbitrarily many CRT factors. -/
theorem support_normalize (bound modulus : ℕ) :
    support (min bound (2^63)) (if modulus < 2^64 then modulus else 0) =
      support bound modulus := by
  ext x
  simp only [support, mem_filter, mem_Icc]
  refine and_congr_right fun hx => ?_
  have h : x.natAbs ≤ 2^63 := by omega
  by_cases hm : modulus < 2^64
  · rw [ite_eq_left hm]
    have := Nat.mod_le x.natAbs modulus
    split <;> omega
  · rw [ite_eq_right hm, ite_eq_left rfl, ite_eq_right (show modulus ≠ 0 by omega),
        Nat.mod_eq_of_lt (show x.natAbs < modulus by omega)]
    omega

/-- The runtime chooses the box only for a short ordinary interval.
A centered cutoff can admit values outside that interval. -/
theorem extended {σ : ℝ} (hs : 0 < σ) (bits bound modulus : ℕ) (hbits : σ ≤ (2^bits : ℕ))
    (x : support bound modulus) :
    let S := support bound modulus
    let box := decide (modulus = 0 ∧ bound < 2^bits)
    let t := if box then bound+1 else 2^bits
    HasSum (fun i : ℕ => (1 - ∑ y : S, attempt σ t box y) ^ i * attempt σ t box x)
      (gw (width σ) x / ∑ y : S, gw (width σ) y) := by
  dsimp only
  apply first_success hs
  · split <;> positivity
  · intro h
    rw [h]
    exact hbits
  · intro h y hy
    simp only [h, ↓reduceIte]
    have hm := (of_decide_eq_true h).1
    have hy' := (Finset.mem_filter.mp hy).2
    simp only [hm, ite_true] at hy'
    exact Nat.lt_succ_of_le hy'

theorem width_pos {σ : ℝ} (hs : 0 < σ) : 0 < width σ := by
  unfold width
  positivity

theorem admissible {σ : ℝ} (hs : 0 < σ) (bound modulus : ℕ) :
    ∃ x ∈ (support bound modulus : Set ℤ), x ∈ (gaussZ (width σ) (width_pos hs)).support := by
  refine ⟨0, zero_mem bound modulus, ?_⟩
  rw [PMF.mem_support_iff, gaussZ_apply (width_pos hs)]
  exact (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top).ne'

/-- Probability of each integer at the first successful attempt with
independent random bits. Rejection includes signed range checks. -/
def mass (σ : ℝ) (bits bound modulus : ℕ) (x : ℤ) : ENNReal :=
  let S := support bound modulus
  let box := decide (modulus = 0 ∧ bound < 2^bits)
  let t := if box then bound+1 else 2^bits
  if x ∈ S then
    ENNReal.ofReal (∑' i : ℕ, (1 - ∑ y : S, attempt σ t box y) ^ i * attempt σ t box x)
  else 0

private theorem normalize_ratio (a b d : ENNReal) (hd : d ≠ 0) (ht : d ≠ ⊤) :
    a / b = a / d / (b / d) := by
  simp only [div_eq_mul_inv]
  exact (ENNReal.mul_div_mul_right a b (ENNReal.inv_ne_zero.mpr ht)
    (ENNReal.inv_ne_top.mpr hd)).symm

/-- Equality with the existing discrete Gaussian PMF conditioned on the
allowed outputs, including zero probability outside the cutoff. -/
theorem distribution {σ : ℝ} (hs : 0 < σ) (bits bound modulus : ℕ)
    (hbits : σ ≤ (2^bits : ℕ)) :
    mass σ bits bound modulus =
      ⇑((gaussZ (width σ) (width_pos hs)).filter (support bound modulus)
        (admissible hs bound modulus)) := by
  funext x
  let S := support bound modulus
  by_cases hx : x ∈ S
  · let w := width σ
    have hw : 0 < w := width_pos hs
    have hp : 0 < ∑ y : S, gw w y :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨x,hx⟩, mem_univ _⟩
    have hz : ENNReal.ofReal (Mz w) ≠ 0 := (ENNReal.ofReal_pos.mpr (Mz_pos hw)).ne'
    have hsum : (∑' y : ℤ, (S : Set ℤ).indicator (⇑(gaussZ w hw)) y) =
        ∑ y : S, gaussZ w hw y := by
      rw [← _root_.tsum_subtype (S : Set ℤ) (⇑(gaussZ w hw)), tsum_fintype]
      rfl
    have h := (extended hs bits bound modulus hbits ⟨x, hx⟩).tsum_eq
    dsimp only [mass]
    rw [ite_eq_left (show x ∈ support bound modulus from hx), h, PMF.filter_apply,
        Set.indicator_of_mem (show x ∈ (S : Set ℤ) from hx), hsum]
    change ENNReal.ofReal (gw w x / ∑ y : S, gw w y) =
      gaussZ w hw x / ∑ y : S, gaussZ w hw y
    simp_rw [gaussZ_apply (σ := w) hw]
    rw [← ENNReal.sum_div, ENNReal.ofReal_div_of_pos hp,
      ENNReal.ofReal_sum_of_nonneg (fun (y : S) _ => (show 0 < gw w y from Real.exp_pos _).le)]
    exact normalize_ratio _ _ _ hz ENNReal.ofReal_ne_top
  · rw [PMF.filter_apply_eq_zero_of_notMem _ (show x ∉ (S : Set ℤ) from hx)]
    simp only [mass, S] at hx ⊢
    simp [hx]

/-- The argument conversion in the launcher preserves the output law
even if replacing a large modulus changes the choice of proposal. -/
theorem normalize_parameters {σ : ℝ} (hs : 0 < σ) (bits bound modulus : ℕ)
    (hbits : σ ≤ (2^bits : ℕ)) :
    mass σ bits (min bound (2^63)) (if modulus < 2^64 then modulus else 0) =
      mass σ bits bound modulus := by
  rw [distribution hs bits _ _ hbits, distribution hs bits bound modulus hbits]
  let p := gaussZ (width σ) (width_pos hs)
  have same (s t : Finset ℤ) (e : s = t) (a : ∃ x ∈ (s : Set ℤ), x ∈ p.support)
      (b : ∃ x ∈ (t : Set ℤ), x ∈ p.support) : ⇑(p.filter s a) = ⇑(p.filter t b) := by
    subst t
    rfl
  exact same _ _ (support_normalize bound modulus) _ _

end
end SigabaNeo.Lattices.GPU.Gaussian

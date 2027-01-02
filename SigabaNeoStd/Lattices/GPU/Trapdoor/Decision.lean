import SigabaNeoStd.Lattices.GPU.Trapdoor.Interval
import SigabaNeoStd.Lattices.GPU.Trapdoor.Coin
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Pi
import SigabaNeoStd.Lattices.GPU.Trapdoor.Endpoints
import SigabaNeoStd.Lattices.GPU.Trapdoor.Inputs

/-!
# The correction decision on a single reused coin

A comparison may stop at a decisive prefix. A tie requests another
partial sum or a fixed-point comparison at the two current endpoints.
The last round compares with the upper cost. The law below counts
acceptances on one coin space, even when the number of rounds depends
on that same coin.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

namespace Decision

def prob (x : ℝ) := Real.exp (-Real.pi * x)

def Valid (x : ℝ) (c : ComparisonCoin) (result : Bool) : Prop :=
  if result then (c.val:ℝ) / 2^192 ≤ prob x
  else prob x ≤ (c.val:ℝ) / 2^192 + 1/2^189

theorem prob_anti : Antitone prob := fun _ _ h ↦
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr Real.pi_pos.le))

theorem prob_le_one {x : ℝ} (hx : 0 ≤ x) : prob x ≤ 1 := by
  simpa [prob] using prob_anti hx

theorem fixed (r : ℕ) :
    (cutoff piUp r 0 : ℝ) / 2^192 ≤ prob (value r) ∧
    prob (value r) ≤ (cutoff piUp r 0 : ℝ) / 2^192 + 1/2^190 := by
  have h : 2^224 * value r = (r:ℝ) := by unfold value; field_simp
  have v := cutoff_bound (r := r) (u := value r) piUp_bounds
    (show 0 < 16 by decide) (by rw [h]; exact ⟨le_rfl, by linarith⟩)
  have e := prob_le_one (x := value r) (by unfold value; positivity)
  unfold prob at e
  simp only [pow_zero, one_mul, min_eq_right e] at v
  exact v

theorem saturated {x : ℝ} (hx : 64 ≤ x) (c : ComparisonCoin) : Valid x c false := by
  have he := (fixed (64 * 2^224)).2
  rw [show cutoff piUp (64 * 2^224) 0 = 0 from ite_eq_left le_rfl,
    show value (64 * 2^224) = 64 by norm_num [value], Nat.cast_zero] at he
  change prob x ≤ _
  exact (prob_anti hx).trans (he.trans (by linarith [Nat.cast_nonneg (α := ℝ) c.val]))

theorem large {x : ℝ} (hx : 8 ≤ x) {c : ComparisonCoin} (hc : (highBits c).val ≠ 0) :
    Valid x c false := by
  have h2 : (2:ℝ)^26 = Real.exp (26 * Real.log 2) := by
    rw [show (26:ℝ) = ↑(26:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
  have hp : prob x ≤ 1 / 2^26 := by
    rw [h2, one_div, ← Real.exp_neg, prob, Real.exp_le_exp]
    linarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (by linarith : 0 ≤ x)]
  have hc' : (1:ℝ) ≤ (highBits c).val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
  change prob x ≤ _
  linarith [(highBits_bounds c).1]

theorem quick_valid {b : Bounds} {x : ℝ} {c : ComparisonCoin} {r : Bool}
    (hl : value b.lo ≤ x) (hu : x ≤ value b.hi) (hs : value b.hi ≤ 2*x+1)
    (e : (data b).test 0 (highBits c) = some r) : Valid x c r := by
  have hlo := (lo_le b.lo).trans hl
  have hhi := hu.trans (le_hi b.hi)
  unfold FilterData.test at e
  simp only [show (0:ℕ) ≠ 16 by decide, false_or, Nat.add_zero] at e
  split at e
  · rename_i h64
    cases e
    exact saturated (h64.trans hlo) c
  split at e
  · rename_i h64
    split at e
    · cases e
    · rename_i hp
      cases e
      apply large _ hp
      by_contra! hn
      have h17 : value b.hi ≤ 17 := by linarith
      change 64 ≤ hiArg b.hi at h64
      linarith [hi_slack b.hi h17]
  rename_i h64
  have hv := FastExp.encloses (lo_nonneg b.lo) hlo hhi (not_le.mp h64).le (steps b (hl.trans hu) (not_le.mp h64))
  rw [← neg_mul] at hv
  split at e
  · rename_i hh
    cases e
    change prob x ≤ _
    unfold prob
    linarith [(highBits_bounds c).1, hv.2.2]
  split at e
  · rename_i hh
    cases e
    change _ ≤ prob x
    unfold prob
    linarith [(highBits_bounds c).2, hv.2.1]
  cases e

theorem high_yes {b : Bounds} {x : ℝ} {c : ComparisonCoin}
    (hu : x ≤ value b.hi) (h : c.val < cutoff piUp b.hi 0) :
    Valid x c true :=
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.le) (by positivity)).trans
    ((fixed b.hi).1.trans (prob_anti hu))

theorem low_no {b : Bounds} {x : ℝ} {c : ComparisonCoin}
    (hl : value b.lo ≤ x) (h : cutoff piUp b.lo 0 ≤ c.val) :
    Valid x c false := by
  change prob x ≤ _
  exact (prob_anti hl).trans ((fixed b.lo).2.trans
    (add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) (by norm_num)))

theorem last_no {b : Bounds} {x : ℝ} {c : ComparisonCoin}
    (hx : 0 ≤ x) (hu : x ≤ value b.hi) (he : value b.hi ≤ x + 1/2^214)
    (h : cutoff piUp b.hi 0 ≤ c.val) : Valid x c false := by
  have hp : 0 ≤ prob x := (Real.exp_pos _).le
  have hu' : 0 ≤ Real.pi * (value b.hi - x) :=
    mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu)
  have hw := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-Real.pi * (value b.hi - x))) hp
  rw [prob, ← Real.exp_add,
    show -Real.pi * (value b.hi - x) + -Real.pi*x = -Real.pi * value b.hi by ring] at hw
  have h1 := mul_le_of_le_one_right hu' (prob_le_one hx)
  have h2 := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sub_nonneg.mpr hu)
  have h3 : (cutoff piUp b.hi 0 : ℝ) ≤ c.val := Nat.cast_le.mpr h
  have h4 := (fixed b.hi).2
  change prob x ≤ _
  unfold prob at h1 h4 ⊢
  linarith

/-- Reuse the original coin at each refinement. At round zero only the
fast test runs. At the cap the upper endpoint breaks a remaining tie. -/
def rounds (bd : ℕ → Bounds) (c : ComparisonCoin) : ℕ → ℕ → Bool
  | k, 0 => (Double.PTX.quick (bd k) (highBits c)).getD
      (decide (c.val < Fixed.cutoff (bd k).hi 0))
  | k, n+1 =>
    let next := rounds bd c (k+1) n
    (Double.PTX.quick (bd k) (highBits c)).getD
      (if k = 0 then next else if c.val < Fixed.cutoff (bd k).hi 0 then true
       else if Fixed.cutoff (bd k).lo 0 ≤ c.val then false else next)

variable {n m : ℕ} {X : Integral m n} {scale : ℕ} {p : ZV m}

private theorem defer {x : ℝ} {b : Bounds} {c : ComparisonCoin} {r : Bool}
    (hl : value b.lo ≤ x) (hu : x ≤ value b.hi) (hv : Valid x c r) :
    Valid x c (if c.val < cutoff piUp b.hi 0 then true
        else if cutoff piUp b.lo 0 ≤ c.val then false else r) := by
  have hcase (a d : ℕ) (hy : c.val < a → Valid x c true)
      (hn : d ≤ c.val → Valid x c false) :
      Valid x c (if c.val < a then true else if d ≤ c.val then false else r) := by
    split
    · exact hy ‹_›
    · split
      · exact hn ‹_›
      · exact hv
  exact hcase _ _ (high_yes hu) (low_no hl)

theorem rounds_valid (hr : rowBound X ≤ 2^35) (hs : scale ≤ 30) (hn : n ≤ 2^16)
    (hd : firstTerm (scaledImage (realM X) scale (realV p)) ≤ 64)
    (c : ComparisonCoin) {k fuel : ℕ} (h : k + fuel = 224) :
    Valid (cost X scale p) c (rounds (interval X scale p) c k fuel) := by
  induction fuel generalizing k with
  | zero =>
    obtain ⟨hl, hu, ha, he⟩ := interval_spec hr hs hn hd (k := k) (by omega)
    have hhi := (interval_fits hr hs hn hd (k := k) (by omega)).2.1
    rw [rounds, Double.PTX.interval_eq hr hs hn hd (k := k) (by omega) c,
      Fixed.cutoff_eq hhi (by decide)]
    cases e : (data (interval X scale p k)).test 0 (highBits c) with
    | some b => exact quick_valid hl hu ha e
    | none =>
      simp only [Option.getD_none]
      by_cases hyes : c.val < cutoff piUp (interval X scale p k).hi 0
      · rw [decide_eq_true hyes]
        exact high_yes hu hyes
      · rw [decide_eq_false hyes]
        exact last_no ((show 0 ≤ value (interval X scale p k).lo by unfold value; positivity).trans hl) hu
          (he (by omega)) (not_lt.mp hyes)
  | succ fuel ih =>
    have hnext := ih (k := k+1) (by omega)
    obtain ⟨hl, hu, ha, -⟩ := interval_spec hr hs hn hd (k := k) (by omega)
    obtain ⟨hlo, hhi, -⟩ := interval_fits hr hs hn hd (k := k) (by omega)
    rw [rounds, Double.PTX.interval_eq hr hs hn hd (k := k) (by omega) c,
      Fixed.cutoff_eq hhi (by decide), Fixed.cutoff_eq hlo (by decide)]
    cases e : (data (interval X scale p k)).test 0 (highBits c) with
    | some b => exact quick_valid hl hu ha e
    | none =>
      simp only [Option.getD_none]
      by_cases hk : k = 0
      · rw [ite_eq_left hk]
        exact hnext
      rw [ite_eq_right hk]
      exact defer hl hu hnext

theorem rounds_congr {bd bd' : ℕ → Bounds} (c : ComparisonCoin) {k fuel : ℕ}
    (he : ∀ j, k ≤ j → j ≤ k + fuel → bd j = bd' j) :
    rounds bd c k fuel = rounds bd' c k fuel := by
  induction fuel generalizing k with
  | zero => rw [rounds, rounds, he k le_rfl (by omega)]
  | succ n ih =>
    rw [rounds, rounds, he k le_rfl (by omega)]
    rw [ih (k := k+1) (fun j h h' ↦ he j (by omega) (by omega))]

def choose (first : ℕ) (bd : ℕ → Bounds) (c : ComparisonCoin) :=
  if 64 * 2^224 ≤ first then false else rounds bd c 0 224

def accept (X : Integral m n) (scale : ℕ) (p : ZV m) (c : ComparisonCoin) :=
  choose (word (firstTerm (scaledImage (realM X) scale (realV p)))) (interval X scale p) c

theorem accept_valid (hr : rowBound X ≤ 2^35) (hs : scale ≤ 30) (hn : n ≤ 2^16)
    (p : ZV m) (c : ComparisonCoin) :
    Valid (cost X scale p) c (accept X scale p c) := by
  have h0 : 0 ≤ firstTerm (scaledImage (realM X) scale (realV p)) :=
    div_nonneg (sq_nonneg' _) (by positivity)
  rw [accept, choose, word]
  split <;> rename_i h <;> rw [Nat.le_floor_iff (mul_nonneg h0 (by positivity))] at h <;> push_cast at h
  · apply saturated _ _
    exact (show 64 ≤ firstTerm (scaledImage (realM X) scale (realV p)) by linarith).trans
      (first_le_cost hr p scale)
  · exact rounds_valid hr hs hn (by linarith) c rfl

def acceptLaw (X : Integral m n) (scale : ℕ) (p : ZV m) :=
  (PMF.uniformOfFintype (Word64 × Word64 × Word64)).map (accept X scale p ∘ coin3)

theorem acceptLaw_eq (X : Integral m n) (scale : ℕ) (p : ZV m) :
    acceptLaw X scale p = (PMF.uniformOfFintype ComparisonCoin).map (accept X scale p) := by
  rw [acceptLaw, ← PMF.map_comp, coin3_law]

theorem accept_close (hr : rowBound X ≤ 2^35) (hs : scale ≤ 30) (hn : n ≤ 2^16)
    (p : ZV m) (hc : 0 ≤ cost X scale p) :
    CloseTo (acceptLaw X scale p)
      (Retry.flip (rho (cost X scale p)) (rho_le_one hc)) (1/2^188) := by
  rw [acceptLaw_eq]
  refine coin_close _ (Real.exp_pos _).le (prob_le_one hc) ?_ ?_
  · intro c e
    have h := accept_valid hr hs hn p c
    rw [e] at h
    exact h
  · intro c e
    have h := accept_valid hr hs hn p c
    rw [e] at h
    exact h

end Decision

end
end SigabaNeo.Lattices.GPU.Trapdoor

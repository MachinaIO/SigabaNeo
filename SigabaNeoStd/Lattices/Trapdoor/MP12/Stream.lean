import SigabaNeoStd.Lattices.Trapdoor.MP12.Retry

/-!
# A bounded stream of scalar rejections

A sampler that needs `k` scalar draws, each by rejection, may share one budget
of `n` attempts between all of them: a rejected attempt repeats the current
draw and an accepted one moves to the next draw. `Plan α k` is such a sampler
with `k` draws left, and `Plan.run p n` its law under a budget of `n`
attempts, with `none` when the budget runs out.

`Models δ pmin p d` states that every trial of `p` is within `δ` of a trial
that accepts with a probability `a ≥ pmin` and then draws from an ideal
scalar law, and that `d` is the resulting ideal output law. Then `p.run n` is
within `n * δ + 4 ^ k * (1 - 3 / 4 * pmin) ^ n` of `d.map some`
(`Models.close`). The second term bounds the probability of fewer than `k`
acceptances in `n` attempts by the exponential Markov inequality: one attempt
multiplies the weight `4 ^ (draws left)` by at most `1 - 3 / 4 * pmin` on
average.

`Models.white_close` and `Models.gadget_close` instantiate the bound at the
budgets of the two scalar streams.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Stream

open scoped ENNReal
open Cslib.Probability
noncomputable section

variable {α : Type}

/-- A sampler with `k` scalar draws left. `done x` returns `x`. `step trial next`
makes one attempt `trial` at the next scalar and continues with `next z` once
the scalar `z` is accepted. -/
inductive Plan (α : Type) : ℕ → Type
  | done (x : α) : Plan α 0
  | step {k : ℕ} (trial : PMF (Option ℤ)) (next : ℤ → Plan α k) : Plan α (k+1)

/-- The law of a plan under a budget of `n` attempts shared by all its draws.
A rejected attempt repeats the same draw, an accepted one continues with the
next draw, and the result is `none` when the budget runs out. -/
def Plan.run : {k : ℕ} → Plan α k → ℕ → PMF (Option α)
  | _, .done x, _ => PMF.pure (some x)
  | _, .step _ _, 0 => PMF.pure none
  | _, .step trial next, n+1 => trial.bind fun o ↦
      match o with
      | none => Plan.run (.step trial next) n
      | some z => Plan.run (next z) n

@[simp] theorem Plan.run_done (x : α) (n : ℕ) : (Plan.done x).run n = PMF.pure (some x) := by
  cases n <;> rfl

@[simp] theorem Plan.run_step_zero {k : ℕ} (trial : PMF (Option ℤ)) (next : ℤ → Plan α k) :
    (Plan.step trial next).run 0 = PMF.pure none := rfl

theorem Plan.run_step_succ {k : ℕ} (trial : PMF (Option ℤ)) (next : ℤ → Plan α k) (n : ℕ) :
    (Plan.step trial next).run (n+1) = trial.bind fun o ↦
      match o with
      | none => (Plan.step trial next).run n
      | some z => (next z).run n := rfl

/-- The outputs a plan can reach through accepted scalars of positive
probability. -/
inductive Plan.Reach : {k : ℕ} → Plan α k → α → Prop
  | done (x : α) : Plan.Reach (.done x) x
  | step {k : ℕ} {trial : PMF (Option ℤ)} {next : ℤ → Plan α k} {z : ℤ} {x : α}
      (hz : some z ∈ trial.support) (h : Plan.Reach (next z) x) :
      Plan.Reach (.step trial next) x

/-- Every output of a run follows a sequence of accepted scalars. -/
theorem Plan.reach_of_run {k : ℕ} {p : Plan α k} {n : ℕ} {x : α}
    (h : some x ∈ (p.run n).support) : p.Reach x := by
  induction n generalizing k p with
  | zero =>
    cases p with
    | done y =>
      rw [Plan.run_done, PMF.support_pure, Set.mem_singleton_iff, Option.some_inj] at h
      exact h ▸ .done y
    | step trial next => simp at h
  | succ n ih =>
    cases p with
    | done y =>
      rw [Plan.run_done, PMF.support_pure, Set.mem_singleton_iff, Option.some_inj] at h
      exact h ▸ .done y
    | step trial next =>
      rw [Plan.run_step_succ, PMF.mem_support_bind_iff] at h
      obtain ⟨o, ho, hx⟩ := h
      cases o with
      | none => exact ih hx
      | some z => exact .step ho (ih hx)

/-- One ideal attempt: accept with probability `a`, then draw from `d`. -/
def thin (a : ℝ≥0∞) (ha : a ≤ 1) (d : PMF ℤ) : PMF (Option ℤ) :=
  (Retry.flip a ha).bind fun b ↦ if b then d.map some else PMF.pure none

theorem map_some_some {β : Type} (μ : PMF β) (z : β) : μ.map some (some z) = μ z := by
  rw [PMF.map_apply, tsum_eq_single z (fun w hw ↦ by simp [hw.symm])]
  simp

theorem map_some_none {β : Type} (μ : PMF β) : μ.map some none = 0 := by
  simp [PMF.map_apply]

theorem thin_some (a : ℝ≥0∞) (ha : a ≤ 1) (d : PMF ℤ) (z : ℤ) :
    thin a ha d (some z) = a * d z := by
  rw [thin, PMF.bind_apply, tsum_bool]
  simp

theorem thin_none (a : ℝ≥0∞) (ha : a ≤ 1) (d : PMF ℤ) : thin a ha d none = 1 - a := by
  rw [thin, PMF.bind_apply, tsum_bool]
  simp

/-- Continuing after an ideal attempt mixes the rejected and the accepted
continuation. -/
theorem thin_bind {β : Type} (a : ℝ≥0∞) (ha : a ≤ 1) (d : PMF ℤ) (g : Option ℤ → PMF β) :
    (thin a ha d).bind g =
      (Retry.flip a ha).bind fun b ↦ if b then d.bind fun z ↦ g (some z) else g none := by
  rw [thin, PMF.bind_bind]
  refine congrArg _ (funext fun b ↦ ?_)
  cases b
  · simp
  · simp [PMF.bind_map, Function.comp_def]

/-- `Models δ pmin p d`: every trial of `p` is within `δ` of an ideal attempt
accepting with probability at least `pmin`, and `d` is the law of the output
when every scalar follows its ideal law. -/
inductive Models {α : Type} (δ pmin : ℝ≥0∞) : {k : ℕ} → Plan α k → PMF α → Prop
  | done (x : α) : Models δ pmin (.done x) (PMF.pure x)
  | step {k : ℕ} {trial : PMF (Option ℤ)} {next : ℤ → Plan α k} {a : ℝ≥0∞} (ha : a ≤ 1)
      {d : PMF ℤ} {f : ℤ → PMF α} (hp : pmin ≤ a) (ht : CloseTo trial (thin a ha d) δ)
      (hn : ∀ z, Models δ pmin (next z) (f z)) :
      Models δ pmin (.step trial next) (d.bind f)

theorem closeTo_one {β : Type} (μ ν : PMF β) : CloseTo μ ν 1 := fun event ↦
  (PMF.toOuterMeasure_le_one μ event).trans le_add_self

/-- Continuations within an error depending on the first outcome give
mixtures within the average error. -/
theorem closeTo_bind_tsum {β γ : Type} (μ : PMF β) {f g : β → PMF γ} {err : β → ℝ≥0∞}
    (h : ∀ b, CloseTo (f b) (g b) (err b)) :
    CloseTo (μ.bind f) (μ.bind g) (∑' b, μ b * err b) := fun event ↦ by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc ∑' b, μ b * (f b).toOuterMeasure event
      ≤ ∑' b, μ b * ((g b).toOuterMeasure event + err b) :=
        tsum_le_tsum fun b ↦ mul_le_mul_of_nonneg_left (h b event) zero_le
    _ = ∑' b, μ b * (g b).toOuterMeasure event + ∑' b, μ b * err b := by
        simp only [mul_add, tsum_add]

/-- One attempt with acceptance probability `a ≥ pmin` shrinks the weight
`4 ^ (draws left)` by the factor `1 - 3 / 4 * pmin`. -/
theorem decay_step {a pmin : ℝ≥0∞} (ha : a ≤ 1) (hp : pmin ≤ a) :
    a + (1 - a) * 4 ≤ 4 * (1 - 3 / 4 * pmin) := by
  have e : (4 : ℝ≥0∞) * (3 / 4 * pmin) = 3 * pmin := by
    rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hpt : 3 * pmin ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top ENNReal.one_ne_top (hp.trans ha))
  rw [ENNReal.mul_sub (fun _ _ ↦ by norm_num), mul_one, e]
  refine ENNReal.le_sub_of_add_le_right hpt ?_
  calc a + (1 - a) * 4 + 3 * pmin ≤ a + (1 - a) * 4 + 3 * a := by gcongr
    _ = 4 * (a + (1 - a)) := by ring
    _ = 4 := by rw [add_tsub_cancel_of_le ha, mul_one]

/-- **A shared budget of attempts.** A plan whose trials are within `δ` of
ideal attempts accepting with probability at least `pmin` is, under a budget
of `n` attempts, within `n * δ + 4 ^ k * (1 - 3 / 4 * pmin) ^ n` of its ideal
output law. -/
theorem Models.close {δ pmin : ℝ≥0∞} {k : ℕ} {p : Plan α k} {d : PMF α}
    (h : Models δ pmin p d) (n : ℕ) :
    CloseTo (p.run n) (d.map some) (n * δ + 4 ^ k * (1 - 3 / 4 * pmin) ^ n) := by
  induction n generalizing k p d with
  | zero =>
    cases h with
    | done x =>
      rw [Plan.run_done, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
    | step ha hp ht hn =>
      refine (closeTo_one _ _).mono (le_add_left ?_)
      rw [pow_zero, mul_one]
      exact one_le_pow₀ (by norm_num)
  | succ n ih =>
    cases h with
    | done x =>
      rw [Plan.run_done, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
    | @step k trial next a ha d f hp ht hn =>
      rw [Plan.run_step_succ]
      refine ((ht.bind_left _).trans (ε := δ)
        (δ := (1 - a) * (n * δ + 4 ^ (k+1) * (1 - 3 / 4 * pmin) ^ n) +
          a * (n * δ + 4 ^ k * (1 - 3 / 4 * pmin) ^ n)) ?_).mono ?_
      · rw [thin_bind, ← PMF.bind_const (Retry.flip a ha) ((d.bind f).map some)]
        have hb := closeTo_bind_tsum (Retry.flip a ha)
          (f := fun b ↦ if b then d.bind fun z ↦ (next z).run n
            else (Plan.step trial next).run n)
          (g := fun _ ↦ (d.bind f).map some)
          (err := fun b ↦ if b then n * δ + 4 ^ k * (1 - 3 / 4 * pmin) ^ n
            else n * δ + 4 ^ (k+1) * (1 - 3 / 4 * pmin) ^ n) (fun b ↦ by
            cases b
            · exact ih (Models.step ha hp ht hn)
            · simp only [ite_true]
              rw [PMF.map_bind]
              exact CloseTo.bind_right d fun z _ ↦ ih (hn z))
        simpa [tsum_bool, add_comm] using hb
      · calc δ + ((1 - a) * (n * δ + 4 ^ (k+1) * (1 - 3 / 4 * pmin) ^ n) +
              a * (n * δ + 4 ^ k * (1 - 3 / 4 * pmin) ^ n))
            = δ + ((a + (1 - a)) * (n * δ) +
              (a + (1 - a) * 4) * (4 ^ k * (1 - 3 / 4 * pmin) ^ n)) := by ring
          _ ≤ δ + (1 * (n * δ) +
              4 * (1 - 3 / 4 * pmin) * (4 ^ k * (1 - 3 / 4 * pmin) ^ n)) := by
            rw [add_tsub_cancel_of_le ha]
            gcongr
            exact decay_step ha hp
          _ = ((n+1 : ℕ) : ℝ≥0∞) * δ + 4 ^ (k+1) * (1 - 3 / 4 * pmin) ^ (n+1) := by
            push_cast
            ring

/-- Decide a closed inequality between finite numerals through the reals. -/
local macro "real_le" : tactic => `(tactic| (
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal]))

/-- The same for a sum of two terms on the left. -/
local macro "real_sum_le" : tactic => `(tactic| (
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow]))

/-- The decay factor of a real acceptance bound. -/
theorem decay_ofReal {x : ℝ≥0∞} {r : ℝ} (h : x + ENNReal.ofReal r = 1) :
    1 - x = ENNReal.ofReal r := by
  rw [← h, ENNReal.add_sub_cancel_left]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans h.le)

/-- Acceptance at least `49 / 100` gives the decay factor `253 / 400`. -/
theorem white_decay : (1:ℝ≥0∞) - 3/4*(49/100) = ENNReal.ofReal (253/400) := by
  refine decay_ofReal ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal]

/-- The error of 128 draws under 768 attempts. Six attempts per draw shrink the
weight by `4 * (253 / 400) ^ 6 < 2 ^ (-5 / 3)`. -/
theorem white_num :
    ((768:ℕ):ℝ≥0∞) * (1/2^180) + 4^128 * (1 - 3/4*(49/100))^768 ≤ 1/2^169 := by
  rw [white_decay]
  generalize hA : ENNReal.ofReal (253/400) = A
  have h1 : A^18 * 4^3 ≤ 1/2^5 := by subst hA; real_le
  have h2 : A^12 * 4^2 ≤ 1 := by subst hA; real_le
  calc ((768:ℕ):ℝ≥0∞) * (1/2^180) + 4^128 * A^768
      = ((768:ℕ):ℝ≥0∞) * (1/2^180) + (A^18 * 4^3)^42 * (A^12 * 4^2) := by ring
    _ ≤ ((768:ℕ):ℝ≥0∞) * (1/2^180) + (1/2^5)^42 * 1 := by gcongr
    _ ≤ 1/2^169 := by real_sum_le

/-- Acceptance at least `249 / 1000` gives the decay factor `3253 / 4000`. -/
theorem gadget_decay : (1:ℝ≥0∞) - 3/4*(249/1000) = ENNReal.ofReal (3253/4000) := by
  refine decay_ofReal ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal]

/-- The error of `w ≤ 60` draws under `576 + 8 * w` attempts. Eight attempts pay
for one draw, as `4 * (3253 / 4000) ^ 8 ≤ 1`, and the other 576 give
`(3253 / 4000) ^ 576 ≤ 2 ^ (-171)`. -/
theorem gadget_num {w : ℕ} (hw : w ≤ 60) :
    ((576 + 8*w : ℕ):ℝ≥0∞) * (1/2^180) + 4^w * (1 - 3/4*(249/1000))^(576 + 8*w) ≤ 1/2^166 := by
  rw [gadget_decay]
  generalize hA : ENNReal.ofReal (3253/4000) = A
  have h1 : 4 * A^8 ≤ 1 := by subst hA; real_le
  have h2 : A^37 ≤ 1/2^11 := by subst hA; real_le
  have h3 : A^21 ≤ 1/2^6 := by subst hA; real_le
  have hn : ((576 + 8*w : ℕ):ℝ≥0∞) ≤ 1056 := by exact_mod_cast (by omega : 576 + 8*w ≤ 1056)
  calc ((576 + 8*w : ℕ):ℝ≥0∞) * (1/2^180) + 4^w * A^(576 + 8*w)
      = ((576 + 8*w : ℕ):ℝ≥0∞) * (1/2^180) + (4 * A^8)^w * ((A^37)^15 * A^21) := by ring
    _ ≤ 1056 * (1/2^180) + 1^w * ((1/2^11)^15 * (1/2^6)) := by gcongr
    _ ≤ 1/2^166 := by rw [one_pow]; real_sum_le

/-- **The spherical stream.** 128 scalar draws accepting with probability at
least `49 / 100` under 768 attempts. -/
theorem Models.white_close {p : Plan α 128} {d : PMF α}
    (h : Models (1 / 2 ^ 180) (49 / 100) p d) :
    CloseTo (p.run 768) (d.map some) (1 / 2 ^ 169) :=
  (h.close 768).mono white_num

/-- **The gadget stream.** `w ≤ 60` scalar draws accepting with probability at
least `249 / 1000` under `576 + 8 * w` attempts. -/
theorem Models.gadget_close {w : ℕ} (hw : w ≤ 60) {p : Plan α w} {d : PMF α}
    (h : Models (1 / 2 ^ 180) (249 / 1000) p d) :
    CloseTo (p.run (576 + 8 * w)) (d.map some) (1 / 2 ^ 166) :=
  (h.close (576 + 8 * w)).mono (gadget_num hw)

end
end SigabaNeo.Lattices.Trapdoor.MP12.Stream

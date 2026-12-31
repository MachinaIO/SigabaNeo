import SigabaNeoStd.Lattices.Trapdoor.MP12.Acceptance
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Bounded retries of the perturbation sampler

One attempt draws a spherical proposal `p` and accepts it with probability
`rho (correction X s g (realV p))`. `Gap.attempts h n` runs up to `n`
independent attempts and returns the first accepted point, or `none` when
every attempt is rejected.

An accepted point follows `h.perturb` exactly, and all `n` attempts are
rejected with probability `(1 - h.acceptProb) ^ n`. Hence `Gap.attempts h n`
is within `(1 - h.acceptProb) ^ n` of `h.perturb.map some`
(`Gap.attempts_close`). A proposal law within `δ` of the spherical one adds
at most `n * δ` (`Gap.attemptsWith_close`).
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
open Cslib.Probability
noncomputable section

namespace Retry

variable {α : Type}

/-- The coin showing `true` with probability `p`. -/
def flip (p : ℝ≥0∞) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then p else 1 - p) (by
    simp [add_tsub_cancel_of_le hp])

@[simp] theorem flip_true (p : ℝ≥0∞) (hp : p ≤ 1) : flip p hp true = p := rfl

@[simp] theorem flip_false (p : ℝ≥0∞) (hp : p ≤ 1) : flip p hp false = 1 - p := rfl

theorem tsum_option (f : Option α → ℝ≥0∞) : ∑' o, f o = f none + ∑' z, f (some z) := by
  rw [tsum_eq_add_tsum_ite none]
  congr 1
  rw [← (Option.some_injective α).tsum_eq]
  · simp
  · intro o ho
    cases o with
    | none => simp at ho
    | some z => exact ⟨z, rfl⟩

/-- The first success among `n` independent trials, and `none` if there is none. -/
def first (a : PMF (Option α)) : ℕ → PMF (Option α)
  | 0 => PMF.pure none
  | n+1 => a.bind fun o ↦
      match o with
      | some z => PMF.pure (some z)
      | none => first a n

variable (a b : PMF (Option α))

theorem first_succ_none (n : ℕ) : first a (n+1) none = a none * first a n none := by
  rw [first, PMF.bind_apply, tsum_option]
  simp

theorem first_succ_some (n : ℕ) (z : α) :
    first a (n+1) (some z) = a (some z) + a none * first a n (some z) := by
  rw [first, PMF.bind_apply, tsum_option, add_comm]
  congr 1
  simp only [PMF.pure_apply]
  rw [tsum_eq_single z (fun w hw ↦ by simp [hw.symm])]
  simp

theorem first_none (n : ℕ) : first a n none = a none ^ n := by
  induction n with
  | zero => simp [first]
  | succ n ih => rw [first_succ_none, ih, pow_succ']

/-- Replacing the trial by one within `δ` costs `δ` per trial. -/
theorem first_close {a b : PMF (Option α)} {δ : ℝ≥0∞} (h : CloseTo a b δ) (n : ℕ) :
    CloseTo (first a n) (first b n) (n * δ) := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    have e : ((n+1 : ℕ) : ℝ≥0∞) * δ = δ + n * δ := by
      push_cast
      ring
    rw [e]
    refine CloseTo.bind h fun o _ ↦ ?_
    cases o with
    | none => exact ih
    | some z => exact (CloseTo.refl _).mono zero_le

end Retry

open Matrix
open scoped Matrix

variable {m k : ℕ} {X : Matrix (Fin m) (Fin k) ℝ} {s g : ℝ}

namespace Gap

/-- One attempt with proposal law `q`: accept the proposal `p` with probability
`rho (correction X s g (realV p))`. -/
def attemptWith (h : Gap X s g) (q : PMF (ZV m)) : PMF (Option (ZV m)) :=
  q.bind fun p ↦
    (Retry.flip (rho (correction X s g (realV p)))
      (rho_le_one (h.correction_nonneg (realV p)))).map fun b ↦ if b then some p else none

/-- One attempt of the perturbation sampler, with the spherical proposal. -/
def attempt (h : Gap X s g) : PMF (Option (ZV m)) :=
  h.attemptWith h.white

theorem attemptWith_some (h : Gap X s g) (q : PMF (ZV m)) (p : ZV m) :
    h.attemptWith q (some p) = q p * rho (correction X s g (realV p)) := by
  rw [attemptWith, PMF.bind_apply, tsum_eq_single p]
  · simp [PMF.map_apply]
  · intro w hw
    simp [PMF.map_apply, hw.symm]

theorem attempt_some (h : Gap X s g) (p : ZV m) :
    h.attempt (some p) = h.perturb p * h.acceptProb := by
  rw [attempt, attemptWith_some, accept_point]

theorem acceptProb_ne_top (h : Gap X s g) : h.acceptProb ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top h.acceptProb_le_one

theorem attempt_none (h : Gap X s g) : h.attempt none = 1 - h.acceptProb := by
  have hs : h.attempt none + ∑' p, h.attempt (some p) = 1 := by
    rw [← Retry.tsum_option, PMF.tsum_coe]
  simp only [attempt_some, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at hs
  exact ENNReal.eq_sub_of_add_eq h.acceptProb_ne_top hs

/-- Up to `n` attempts with proposal law `q`. -/
def attemptsWith (h : Gap X s g) (q : PMF (ZV m)) (n : ℕ) : PMF (Option (ZV m)) :=
  Retry.first (h.attemptWith q) n

/-- The first accepted point among `n` independent attempts, and `none` when
every attempt is rejected. -/
def attempts (h : Gap X s g) (n : ℕ) : PMF (Option (ZV m)) :=
  Retry.first h.attempt n

theorem attempts_none (h : Gap X s g) (n : ℕ) :
    h.attempts n none = (1 - h.acceptProb) ^ n := by
  rw [attempts, Retry.first_none, attempt_none]

theorem attempts_some (h : Gap X s g) (n : ℕ) (p : ZV m) :
    h.attempts n (some p) = (1 - (1 - h.acceptProb) ^ n) * h.perturb p := by
  induction n with
  | zero => simp [attempts, Retry.first]
  | succ n ih =>
    rw [attempts] at ih
    rw [attempts, Retry.first_succ_some, ih, attempt_some, attempt_none]
    have hr : 1 - h.acceptProb ≤ 1 := tsub_le_self
    have hrt : 1 - h.acceptProb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr
    have key : h.acceptProb + (1 - h.acceptProb) * (1 - (1 - h.acceptProb) ^ n) =
        1 - (1 - h.acceptProb) ^ (n+1) := by
      refine ENNReal.eq_sub_of_add_eq (ENNReal.pow_ne_top hrt) ?_
      rw [add_assoc, pow_succ', ← mul_add, tsub_add_cancel_of_le (pow_le_one' hr n), mul_one,
        add_tsub_cancel_of_le h.acceptProb_le_one]
    rw [← key]
    ring

theorem map_some_some (μ : PMF (ZV m)) (p : ZV m) : μ.map some (some p) = μ p := by
  rw [PMF.map_apply, tsum_eq_single p (fun w hw ↦ by simp [hw.symm])]
  simp

/-- **Bounded retries.** The first accepted point among `n` attempts follows
the perturbation law, up to the probability that every attempt is rejected. -/
theorem attempts_close (h : Gap X s g) (n : ℕ) :
    CloseTo (h.attempts n) (h.perturb.map some) ((1 - h.acceptProb) ^ n) := by
  apply closeTo_iff_tsum_tsub_le.2
  rw [Retry.tsum_option, attempts_none]
  have hz (p : ZV m) : h.attempts n (some p) - h.perturb.map some (some p) = 0 := by
    rw [tsub_eq_zero_iff_le, attempts_some, map_some_some]
    exact mul_le_of_le_one_left' tsub_le_self
  simp only [hz, tsum_zero, add_zero]
  exact tsub_le_self

/-- One attempt with a proposal within `δ` of the spherical one. -/
theorem attemptWith_close (h : Gap X s g) {q : PMF (ZV m)} {δ : ℝ≥0∞}
    (hq : CloseTo q h.white δ) : CloseTo (h.attemptWith q) h.attempt δ :=
  hq.bind_left _

/-- **Robustness.** A proposal law within `δ` of the spherical one adds at most
`δ` per attempt. -/
theorem attemptsWith_attempts (h : Gap X s g) {q : PMF (ZV m)} {δ : ℝ≥0∞}
    (hq : CloseTo q h.white δ) (n : ℕ) :
    CloseTo (h.attemptsWith q n) (h.attempts n) (n * δ) :=
  Retry.first_close (h.attemptWith_close hq) n

theorem attemptsWith_close (h : Gap X s g) {q : PMF (ZV m)} {δ : ℝ≥0∞}
    (hq : CloseTo q h.white δ) (n : ℕ) :
    CloseTo (h.attemptsWith q n) (h.perturb.map some) (n * δ + (1 - h.acceptProb) ^ n) :=
  (h.attemptsWith_attempts hq n).trans (h.attempts_close n)

end Gap

end
end SigabaNeo.Lattices.Trapdoor.MP12

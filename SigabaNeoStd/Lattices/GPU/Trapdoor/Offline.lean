import SigabaNeoStd.Lattices.GPU.Trapdoor.Arrays
import SigabaNeoStd.Lattices.GPU.Trapdoor.Decision

/-!
# Perturbation proposals and the retry controller

The outer option distinguishes rejection, which requests a fresh tape,
from a final result. The inner option reports a failed scalar stream.
Only rejection is retried, and a proposal is tested on a single coin.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Profile

section Retry

variable {α β : Type}

theorem first_map (a : PMF (Option α)) (f : α → β) (n : ℕ) :
    Retry.first (a.map (Option.map f)) n = (Retry.first a n).map (Option.map f) := by
  induction n with
  | zero => simp [Retry.first]
  | succ n ih =>
    rw [Retry.first, Retry.first.eq_2 a n, PMF.bind_map, PMF.map_bind]
    apply congrArg (PMF.bind a)
    funext y
    cases y with
    | none => exact ih
    | some x => exact (PMF.pure_map (Option.map f) (some x)).symm

theorem first_support {a : PMF (Option α)} {n : ℕ} {x : α}
    (h : some x ∈ (Retry.first a n).support) : some x ∈ a.support := by
  induction n with
  | zero => simp [Retry.first] at h
  | succ n ih =>
    rw [Retry.first] at h
    obtain ⟨y, hy, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    cases y with
    | none => exact ih hx
    | some y =>
      have e : x = y := by simpa using hx
      exact e.symm ▸ hy

/-- `none` means retry. `some none` is final failure. -/
def submit (test : α → PMF Bool) : Option α → PMF (Option (Option α))
  | none => PMF.pure (some none)
  | some x => (test x).map (fun b ↦ if b then some (some x) else none)

theorem submit_close {p : PMF (Option α)} {q : PMF α} {test ideal : α → PMF Bool}
    {δ ε : ℝ≥0∞} (hp : CloseTo p (q.map some) δ)
    (ht : ∀ x, CloseTo (test x) (ideal x) ε) :
    CloseTo (p.bind (submit test))
      ((q.bind fun x ↦ (ideal x).map fun b ↦ if b then some x else none).map (Option.map some))
      (δ + ε) := by
  have he : (q.map some).bind (submit ideal) =
      (q.bind fun x ↦ (ideal x).map fun b ↦ if b then some x else none).map (Option.map some) := by
    rw [PMF.bind_map, PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext x
    rw [PMF.map_comp]
    dsimp only [Function.comp_def, submit]
    congr 1
    funext b
    cases b <;> rfl
  rw [← he]
  refine hp.bind ?_
  rintro (_ | x) _
  · exact (CloseTo.refl _).mono zero_le
  · exact (ht x).map _

theorem retry_close {a : PMF (Option (Option α))} {b : PMF (Option α)} {δ : ℝ≥0∞}
    (h : CloseTo a (b.map (Option.map some)) δ) (n : ℕ) :
    CloseTo ((Retry.first a n).map Option.join) (Retry.first b n) (n * δ) := by
  have hr := (Retry.first_close h n).map Option.join
  rw [first_map, PMF.map_comp,
    show Option.join ∘ Option.map (some : α → Option α) = id from funext fun x ↦ by
      cases x <;> rfl, PMF.map_id] at hr
  exact hr

end Retry

variable {w b : ℕ} {a : Public w} {t : Secret w} (h : Generated b a t)

def proposalLaw :=
  (whiteLaw w h.base).bind
    (submit (Decision.acceptLaw (flatFin (rowX t)) (Decision.shift b)))

def offline :=
  (Retry.first (proposalLaw h) 128).map Option.join

theorem accept_profile (p : Generated.Coordinates w) :
    CloseTo (Decision.acceptLaw (flatFin (rowX t)) (Decision.shift b) p)
      (Retry.flip (rho (correction (realM (flatFin (rowX t))) (S b) (G b) (realV p)))
        (rho_le_one (h.budget.1.correction_nonneg (realV p)))) (1/2^188) := by
  have he : Decision.cost (flatFin (rowX t)) (Decision.shift b) p =
      correction (realM (flatFin (rowX t))) (S b) (G b) (realV p) := by
    rw [Decision.cost, Decision.proposalWidth_eq h.base, Decision.gadgetWidth_eq h.base]
  have hc := Decision.accept_close (rowBound_le h) (Decision.shift_le b) (coordinates_le h) p
    (by rw [he]; exact h.budget.1.correction_nonneg (realV p))
  simpa only [he] using hc

theorem proposal_close :
    CloseTo (proposalLaw h) (h.budget.1.attempt.map (Option.map some))
      (((136+w)*8:ℕ) * (1/2^168) + 1/2^188) :=
  submit_close (whiteLaw_close h) (accept_profile h)

theorem offline_support {p : Generated.Coordinates w} (hp : some p ∈ (offline h).support) :
    ∀ i, |(p i:ℝ)| ≤ 8 * S b := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  cases o with
  | none => cases e
  | some o =>
    change o = some p at e
    subst o
    obtain ⟨x, hx, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp (first_support ho)
    cases x with
    | none => simp [submit] at he
    | some x =>
      obtain ⟨y, -, he⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      cases y with
      | false => cases he
      | true =>
        have : x = p := by simpa using he
        subst x
        exact whiteLaw_bound hx

theorem offline_close :
    CloseTo (offline h) (h.budget.1.perturb.map some)
      (128 * (((136+w)*8:ℕ) * (1/2^168) + 1/2^188) + ENNReal.ofReal (1/2^160)) := by
  have hc := retry_close (proposal_close h) 128
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hc
  exact hc.trans ((h.budget.1.attempts_close 128).mono h.exhaustion)

end
end SigabaNeo.Lattices.GPU.Trapdoor

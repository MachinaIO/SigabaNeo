import SigabaNeo.Trusted.Submission

/-!
# Standings

Not trusted. Lean checks that a submission's claims are true; it never compares submissions. The
local harness orders eligible submissions by the orders of the metrics of their circuits
(`docs/CIRCUIT.md`), compared lexicographically in a priority the user chooses (`Submission.score`,
`pack`); equal ones keep submission order. Nothing prevents a slower submission from being valid
(docs/DSL.md, §10.4).
-/

namespace SigabaNeo

variable {P : Primitive} {R : Registry}

/-- Pack algorithms by name so rearranging declarations cannot improve the score. -/
def Circuit.Implementation.score (g : Circuit.Implementation)
    (prio : Circuit.Orders → List (Option Circuit.Rate)) : ℕ :=
  let rows := g.report.mergeSort (fun a b => decide (a.1 ≤ b.1))
  Circuit.pack (rows.flatMap fun (_, _, o) => prio o)

/-- Within each algorithm use `prio` (by default work, latency, Component sum). Smaller is better. -/
def Submission.score (u : Submission P R)
    (prio : Circuit.Orders → List (Option Circuit.Rate) := fun o => [o.work, o.latency, o.componentSum]) : ℕ :=
  u.circuit.score prio

/-- Recompute eligibility from the current schedule before ordering by score. -/
def rankSubmissions [Fintype P.PropIndex] (H : R.Strength) (entries : List (CheckedSubmission P R)) :
    List (CheckedSubmission P R) :=
  (eligibleSubmissions H entries).mergeSort
    (fun x y => decide (x.submission.score ≤ y.submission.score))

/-- The local harness keeps the proof of each submission even when a revision makes
its premises ineligible. The standings are computed from the current schedule. -/
structure Standings (P : Primitive) (R : Registry) where
  strength : R.Strength
  entries : List (CheckedSubmission P R) := []

namespace Standings

def submit (s : Standings P R) (entry : CheckedSubmission P R) : Standings P R :=
  { s with entries := s.entries ++ [entry] }

/-- Consume a kernel-checked certificate. Replaying it leaves the schedule unchanged
once the registered rate has reached its bound. -/
def recordAttack [DecidableEq R.Name] [∀ n, DecidableEq (R.Shape n)] (s : Standings P R)
    (n : R.Name) (θ : R.Shape n) (t : Growth) (proof : Broken (R.problem n θ) t) :
    Standings P R :=
  if h : t < s.strength n θ then
    { s with strength := R.lower s.strength n θ t proof h }
  else s

def ranked [Fintype P.PropIndex] (s : Standings P R) : List (CheckedSubmission P R) :=
  rankSubmissions s.strength s.entries

/-- Compare submissions for one problem across registry standings. Each entry retains its
registry and proof. Equal scores preserve board order, then submission order. -/
def rankedTogether [Fintype P.PropIndex] (boards : List ((R : Registry) × Standings P R)) :
    List ((R : Registry) × CheckedSubmission P R) :=
  let eligible := boards.flatMap fun ⟨R, board⟩ =>
    (eligibleSubmissions board.strength board.entries).map fun e =>
      (⟨R, e⟩ : (R : Registry) × CheckedSubmission P R)
  eligible.mergeSort (fun x y => decide (x.2.submission.score ≤ y.2.submission.score))

theorem strength_recordAttack [DecidableEq R.Name] [∀ n, DecidableEq (R.Shape n)]
    (s : Standings P R) (n : R.Name) (θ : R.Shape n) (t : Growth)
    (proof : Broken (R.problem n θ) t) :
    (s.recordAttack n θ t proof).strength n θ = min t (s.strength n θ) := by
  unfold recordAttack
  split_ifs with h
  · simp [Registry.lower, Function.update, min_eq_left h.le]
  · exact (min_eq_right (le_of_not_gt h)).symm

end Standings
end SigabaNeo

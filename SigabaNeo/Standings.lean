import SigabaNeo.Trusted.Submission

/-!
# Standings

Ranking is separate from acceptance. Compare exact counts of submitted NAND
gates at a common public index in the caller's algorithm order. Keep ties
stable. An absent objective cannot make a submission cheaper.
-/

namespace SigabaNeo

variable {P : Primitive} {R : Registry}

/-- Resolve the requested names before evaluating any circuits. Every
position is an algorithm, and the order is explicit when ranking. -/
def Circuit.selectAlgorithms {α : Type} (name : α → String) (rows : List α)
    (order : Option (List String)) : Option (List α) := do
  let names := rows.map name
  guard (names.Nodup && !names.contains "")
  let some wanted := order | return rows
  guard (!wanted.isEmpty && wanted.Nodup)
  wanted.mapM fun n => rows.find? fun row => name row == n

/-- Rank a report that already contains the per-algorithm counts. -/
def Circuit.scoreVector (costs : List (String × Nat)) (order : List String) :
    Option (List Nat) :=
  (selectAlgorithms Prod.fst costs (some order)).map (List.map Prod.snd)

/-- This is also the projection used by the CLI and the NanoClimb probe. -/
def Circuit.networkCosts (g : Circuit.Implementation)
    (network : Nat → String → Circuit.Direct.Plan) (κ : Nat) (order : Option (List String)) :
    Option (List (String × Nat)) := do
  let algorithms ← selectAlgorithms Algorithm.name g.algorithms order
  return algorithms.map fun a => (a.name, (network κ a.name).work)

def Submission.score (u : Submission P R) (κ : Nat) (order : List String) :
    Option (List Nat) := do
  let costs ← Circuit.networkCosts u.circuit u.network κ (some order)
  return costs.map Prod.snd

/-- Evaluate each eligible entry once, then use lexicographic order on unbounded numbers. -/
def byScore {α : Type*} (score : α → Option (List Nat)) (entries : List α) : List α :=
  let rows := entries.filterMap fun e => (score e).map fun s => (s,e)
  (rows.mergeSort fun x y => decide (x.1 ≤ y.1)).map Prod.snd

def rankSubmissions [Fintype P.PropIndex] (H : R.Strength) (entries : List (CheckedSubmission P R))
    (κ : Nat) (order : List String) : List (CheckedSubmission P R) :=
  byScore (fun x => x.submission.score κ order) (eligibleSubmissions H entries)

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

def ranked [Fintype P.PropIndex] (s : Standings P R) (κ : Nat) (order : List String) :
    List (CheckedSubmission P R) :=
  rankSubmissions s.strength s.entries κ order

/-- Compare submissions for one problem across registry standings. Each entry retains its
registry and proof. Equal scores preserve board order, then submission order. -/
def rankedTogether [Fintype P.PropIndex] (boards : List ((R : Registry) × Standings P R))
    (κ : Nat) (order : List String) :
    List ((R : Registry) × CheckedSubmission P R) :=
  let eligible := boards.flatMap fun ⟨R, board⟩ =>
    (eligibleSubmissions board.strength board.entries).map fun e =>
      (⟨R, e⟩ : (R : Registry) × CheckedSubmission P R)
  byScore (fun x => x.2.submission.score κ order) eligible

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

import SigabaNeo.Trusted.Submission

/-!
# Standings

The local harness tracks checked submissions and registry updates. Ranking by
certified NAND cost functions is provided by `SigabaNeoStd.Circuit.Asymptotic`.
-/

namespace SigabaNeo

variable {P : Primitive} {R : Registry}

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
    (n : R.Name) (θ : R.Shape n) (t : Size .bound) (proof : Broken (R.problem n θ) t) :
    Standings P R :=
  if h : t < s.strength n θ then
    { s with strength := R.lower s.strength n θ t proof h }
  else s

theorem strength_recordAttack [DecidableEq R.Name] [∀ n, DecidableEq (R.Shape n)]
    (s : Standings P R) (n : R.Name) (θ : R.Shape n) (t : Size .bound)
    (proof : Broken (R.problem n θ) t) :
    (s.recordAttack n θ t proof).strength n θ = min t (s.strength n θ) := by
  unfold recordAttack
  split_ifs with h
  · simp [Registry.lower, Function.update, min_eq_left h.le]
  · exact (min_eq_right (le_of_not_gt h)).symm

end Standings
end SigabaNeo

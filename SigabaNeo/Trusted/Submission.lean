import SigabaNeo.Trusted.Assumption
import SigabaNeo.Trusted.Primitive
import SigabaNeo.Trusted.TightCost

namespace SigabaNeo

/-- What Design AI hands over: an implementation, the premises of each proposition, and the
claimed cost. -/
structure Submission (P : Primitive) (R : Registry) where
  /-- A machine for each algorithm. -/
  impl : ℕ → Impl P.sig
  /-- The premises of each proposition. -/
  deps : P.PropIndex → List (Premise R)
  /-- The claimed cost. -/
  N : CostRate

variable {P : Primitive} {R : Registry}

/-- The final statement: each proposition holds when its premises do, and the charged implementation
cost has the declared growth on all sufficiently large indices. -/
def Spec (P : Primitive) (R : Registry) (u : Submission P R) : Prop :=
  (∀ i, (∀ d ∈ u.deps i, d.Holds) → P.prop i u.impl) ∧
    CostRate.Matches (fun n => P.cost n (u.impl n)) u.N

/-- Every premise asks for at most the current strength of its assumption. -/
def Submission.Valid (u : Submission P R) (H : R.Strength) : Prop :=
  ∀ i, ∀ d ∈ u.deps i, d.Valid H

/-- The harness checks all premises of a submission over a finite set of obligations. -/
instance {P : Primitive} {R : Registry} [Fintype P.PropIndex] (u : Submission P R)
    (H : R.Strength) : Decidable (u.Valid H) := by
  unfold Submission.Valid
  infer_instance

/-- A submission together with the proof the gate has accepted. -/
structure CheckedSubmission (P : Primitive) (R : Registry) where
  submission : Submission P R
  spec : Spec P R submission

/-- Select submissions whose premises the registry's current strengths cover. -/
def eligibleSubmissions {P : Primitive} {R : Registry} [Fintype P.PropIndex]
    (H : R.Strength) (entries : List (CheckedSubmission P R)) : List (CheckedSubmission P R) :=
  entries.filter (fun e => decide (e.submission.Valid H))

/-- Recompute eligibility from the current schedule before ranking by certified tight cost. -/
def rankSubmissions {P : Primitive} {R : Registry} [Fintype P.PropIndex]
    (H : R.Strength) (entries : List (CheckedSubmission P R)) : List (CheckedSubmission P R) :=
  (eligibleSubmissions H entries).mergeSort
    (fun x y => decide (x.submission.N ≤ y.submission.N))

/-- A proven `Spec` of a submission valid at the current strengths `H` gives each proposition from
the claims, at `H`, of the assumptions its premises name. -/
theorem Spec.prop_of_valid {u : Submission P R} {H : R.Strength} (h : Spec P R u)
    (hv : u.Valid H) (i : P.PropIndex) (ha : ∀ d ∈ u.deps i, R.Holds H d.n) :
    P.prop i u.impl :=
  h.1 i fun d hd => Premise.hardAt (hv i d hd) (ha d hd)

end SigabaNeo

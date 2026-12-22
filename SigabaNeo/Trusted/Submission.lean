import SigabaNeo.Trusted.Assumption
import SigabaNeo.Trusted.Primitive
import SigabaNeo.Trusted.TightCost
import SigabaNeo.Trusted.ExecutionCost

/-!
# Submissions and the statement they prove

A problem is a `Primitive` (its slots filled, its allowed oracles) with a `Registry` (its allowed
assumptions). A submission fills the remaining holes (docs/DSL.md, §9):

* `uses`: the oracles it uses, among those the problem allows (`Submission.oracle` is their join);
* `impl`: a machine for each algorithm, with one channel per algorithm of the oracles used;
* `deps`: the premises of each requirement;
* `cost`: the claimed cost growth of each algorithm.

`Spec P R u`: every requirement holds when its premises do, for every family of implementations of
the oracles used that satisfies their properties; and the cost of each algorithm, its machine's
description length plus the worst total of steps and query charges on one execution, has exactly
the claimed growth
(`CostRate.Matches`: tight). Lean never compares submissions; the standings order eligible
submissions outside the trusted core (`SigabaNeo.Standings`).
-/

namespace SigabaNeo

/-- What Design AI hands over: the oracles used, an implementation, the premises of each
requirement, and the claimed cost of each algorithm. -/
structure Submission (P : Primitive) (R : Registry) where
  /-- The oracles used, among those the problem allows. -/
  uses : List (Fin P.oracles.length) := []
  /-- A machine for each algorithm, with one channel per algorithm of the oracles used. -/
  impl : ℕ → Impl P.sig (Oracle.join (uses.map P.oracles.get)).ops
  /-- The premises of each requirement. -/
  deps : P.PropIndex → List (Premise R)
  /-- The claimed cost of each algorithm. -/
  cost : P.Alg → CostRate

variable {P : Primitive} {R : Registry}

/-- The oracles a submission uses, joined. -/
def Submission.oracle (u : Submission P R) : Oracle := Oracle.join (u.uses.map P.oracles.get)

/-- The cost of algorithm `a` of a submission at index `κ`: its machine's executed cost with
queries charged by the oracles' cost functions. The clock cuts off a path at timeout. -/
noncomputable def Submission.algCost (u : Submission P R) (a : P.Alg) (κ : ℕ) : ℕ :=
  ((u.impl κ).machine a).executionCost (u.oracle.queryCost κ)

/-- The final statement: each requirement holds when its premises do, for every family of
implementations of the oracles used that satisfies their properties; and the cost of each
algorithm has the claimed growth. -/
def Spec (P : Primitive) (R : Registry) (u : Submission P R) : Prop :=
  (∀ i, (∀ d ∈ u.deps i, d.Holds) →
    ∀ I : ℕ → OracleImpl u.oracle.ops, u.oracle.Holds I →
      P.prop i u.oracle u.impl I) ∧
  ∀ a, CostRate.Matches (u.algCost a) (u.cost a)

/-- Every premise asks for at most the current strength of its assumption. -/
def Submission.Valid (u : Submission P R) (H : R.Strength) : Prop :=
  ∀ i, ∀ d ∈ u.deps i, d.Valid H

/-- The closed target for a submitted solution. The type of `u` ties the registry to the
very same assumptions used for the initial validity check. Eligibility can later be checked
against revised strengths without changing the proof of `Spec`. -/
def Submission.Goal {ι : Type} (P : Primitive) (families : ι → Assumption)
    (u : Submission P (Registry.of families)) : Prop :=
  Spec P (Registry.of families) u ∧ u.Valid (Registry.initial families)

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

/-- A proven `Spec` of a submission valid at the current strengths `H` gives each requirement from
the claims, at `H`, of the assumptions its premises name. -/
theorem Spec.prop_of_valid {u : Submission P R} {H : R.Strength} (h : Spec P R u)
    (hv : u.Valid H) (i : P.PropIndex) (ha : ∀ d ∈ u.deps i, R.Holds H d.n)
    (I : ℕ → OracleImpl u.oracle.ops) (hI : u.oracle.Holds I) :
    P.prop i u.oracle u.impl I :=
  h.1 i (fun d hd => Premise.hardAt (hv i d hd) (ha d hd)) I hI

end SigabaNeo

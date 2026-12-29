import SigabaNeo.Trusted.Assumption
import SigabaNeo.Trusted.Primitive
import SigabaNeo.Trusted.Paper
import SigabaNeo.Trusted.Circuit.Plan

/-!
# Submissions and the statement they prove

A problem is a `Primitive` (its slots filled, its allowed oracles) with a `Registry` (its allowed
assumptions). A submission fills the remaining holes (docs/DSL.md, §9):

* `uses`: the oracles it uses, among those the problem allows (`Submission.oracle` is their join);
* `circuit`: one implementation circuit, with an algorithm named after each algorithm of the
  primitive; its oracle node `"i"` queries algorithm `i` of the oracles used;
* `deps`: the premises of each requirement,
* `paper`: the mathematical presentation, indexed by this circuit and its actual oracle channels,
* `circuits`: the submitted open NAND networks, including those of any auxiliary algorithms.

At each index `κ`, algorithm `a` is the program `⟨circuit, (sig a).name, κ⟩` (`Submission.impl`).
The physical cost is the number of NAND gates in the submitted network.
Program costs in reductions remain separate. Lean does not rank submissions.

`Spec P R u` requires a valid circuit with the problem's vocabulary and each required algorithm.
Algorithms that take no randomness call no randomized Component. Every requirement holds when its premises do, for
every family of implementations of the oracles used that satisfies their properties. Lean never
compares submissions; the standings order eligible submissions outside the trusted core
(`SigabaNeo.Standings`).
-/

namespace SigabaNeo

open Circuit

/-- What Design AI hands over: the oracles used, an implementation circuit and the premises of each
requirement. -/
structure Submission (P : Primitive) (R : Registry) where
  /-- The oracles used, among those the problem allows. -/
  uses : List (Fin P.oracles.length) := []
  /-- The implementation circuit, with one algorithm per algorithm of the primitive. -/
  circuit : Implementation
  /-- The premises of each requirement. -/
  deps : P.PropIndex → List (Premise R)
  /-- The optional mathematical view must carry a law for this exact circuit. -/
  paper : Paper.Book circuit (Oracle.join (uses.map P.oracles.get)).ops := .trace
  /-- Physical NAND circuits, specialized only on the public description, index and name. -/
  circuits : Direct.Family

variable {P : Primitive} {R : Registry}

/-- The oracles a submission uses, joined. -/
def Submission.oracle (u : Submission P R) : Oracle := Oracle.join (u.uses.map P.oracles.get)

/-- The program of algorithm `a` at index `κ`. -/
def Submission.program (u : Submission P R) (κ : ℕ) (a : P.Alg) : Program u.oracle.ops :=
  ⟨u.circuit, (P.sig a).name, κ⟩

def Submission.network (u : Submission P R) (κ : ℕ) (name : String) : Direct.Plan :=
  u.circuits u.circuit κ name

/-- Require exact free interactions for every named algorithm, including helpers.
This covers the timing and payload of every query and every possible reply. -/
def Submission.Realized (u : Submission P R) : Prop :=
  ∀ κ name, (u.network κ name).Implements (ops := u.oracle.ops) ⟨u.circuit, name, κ⟩

/-- All primitive algorithms must exist. Helpers such as a simulator are also allowed. -/
abbrev Submission.Matches (u : Submission P R) : Prop :=
  u.circuit.vocabulary = P.vocabulary ∧
    ∀ a : P.Alg, (u.circuit.algorithm? (P.sig a).name).isSome = true

/-- The algorithms that take no randomness call no randomized Component (at any index: the Components called do
not depend on it). -/
def Submission.Deterministic (u : Submission P R) : Prop :=
  ∀ a, (P.sig a).randomized = false → (u.program 0 a).Deterministic

instance (u : Submission P R) : Decidable u.Deterministic := by
  unfold Submission.Deterministic; infer_instance

theorem Submission.program_deterministic (u : Submission P R) (κ : ℕ) (a : P.Alg) :
    (u.program 0 a).Deterministic → (u.program κ a).Deterministic := id

/-- The implementation at each index, defined when the submission is deterministic where it must
be; otherwise an empty circuit. -/
def Submission.impl (u : Submission P R) (h : u.Deterministic) (κ : ℕ) : Impl P.sig u.oracle.ops where
  program := u.program κ
  deterministic a ha := u.program_deterministic κ a (h a ha)

/-- The final statement: the circuit satisfies the generic rules, its deterministic algorithms call
no randomized Component, and each requirement holds when its premises do, for every family of
implementations of the oracles used that satisfies their properties. -/
def Spec (P : Primitive) (R : Registry) (u : Submission P R) : Prop :=
  (u.circuit.Valid ∧ u.Matches ∧ u.Realized) ∧ ∃ h : u.Deterministic,
    ∀ i, (∀ d ∈ u.deps i, d.Holds) →
      ∀ I : ℕ → OracleImpl u.oracle.ops, u.oracle.Holds I →
        P.prop i u.oracle (u.impl h) I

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
    P.prop i u.oracle (u.impl h.2.1) I :=
  h.2.2 i (fun d hd => Premise.hardAt (hv i d hd) (ha d hd)) I hI

end SigabaNeo

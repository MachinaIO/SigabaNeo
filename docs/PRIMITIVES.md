# Primitives, submissions and `Spec`

This is the form of primitives in Section 3.1 of the Sigaba Neo concept
(`SigabaNeo/Trusted/Primitive.lean`), and of submissions and their final statement in Section 3.2
(`SigabaNeo/Trusted/Submission.lean`). Assumptions are in [ASSUMPTIONS.md](ASSUMPTIONS.md).

## Primitives

```lean
structure AlgSig where
  name : String
  inputs : List String      -- the parameters come first and are not listed
  outputs : List String
  randomized : Bool

structure Primitive where
  encodeParams : ℕ → List Bool        -- given to every algorithm first
  Alg          : Type
  sig          : Alg → AlgSig
  PropIndex    : Type
  prop         : PropIndex → (ℕ → Impl sig) → Prop
  cost         : ℕ → Impl sig → ℕ
```

A security proposition fixes any required strength when the primitive is defined. For example,
predicate encryption takes a target for attribute hiding. Its correctness and expressiveness
propositions depend only on the public parameter schedule and implementation.

The types of the variables are not fixed: every variable is a bit string. A primitive fixes an
encoding only for the variables its propositions read (for PE: attributes, predicates, messages),
and the implementation chooses the others (keys, ciphertexts).

**Implementations.** `Impl sig` gives a `Machine` for each algorithm, and a proof that each
algorithm whose signature takes no randomness is `Deterministic` (its transitions ignore the coin).
A `Machine` (`SigabaNeo/Trusted/Machine.lean`, the same model as attackers,
[ASSUMPTIONS.md](ASSUMPTIONS.md)) is cslib-frontier's fair-coin
`Turing.MultiTapePTM tapes Bool (Fin states)` with a clock `time`; it is stopped after `time` steps
if it has not halted, so its worst-case number of steps over all inputs and coins is at most
`time`. Internal parameters chosen by the
implementation (a lattice dimension, say) live in the machines.

**Running an algorithm.** `Impl.run impl a pw xs` writes `encodeTuple (pw :: xs)` on the input tape,
where `encodeTuple` is cslib-frontier's `encList encBits` (each variable framed, then concatenated),
and decodes the output word with `decodeTuple (sig a).outputs.length`. A malformed output word
decodes to empty variables. Use `pw = P.encodeParams n` at index `n`.

## Submissions and `Spec`

```lean
structure Submission (P : Primitive) (R : Registry) where
  impl : ℕ → Impl P.sig
  deps : P.PropIndex → List (Premise R)   -- names, shapes, size schedules and required strengths
  N    : CostRate

def Spec (P : Primitive) (R : Registry) (u : Submission P R) : Prop :=
  (∀ i, (∀ d ∈ u.deps i, d.Holds) → P.prop i u.impl) ∧
  CostRate.Matches (fun n => P.cost n (u.impl n)) u.N

def Submission.Valid (u : Submission P R) (H : R.Strength) : Prop :=
  ∀ i, ∀ d ∈ u.deps i, d.Valid H
```

A premise names an assumption of the harness's registry `R` ([ASSUMPTIONS.md](ASSUMPTIONS.md)),
so a submission cannot bring its own problem or its own strength. A new assumption that Design AI
introduces is registered first, with its claimed strength, and then named.

The two conditions of validity in Section 3.3 are separate:

1. `Spec P R u` is proven once. It mentions only the registered problems, never the strengths, so
   it stays proven when they are lowered.
2. `Submission.Valid u H` compares each required growth after size substitution with the harness's current strengths `H`. The harness
   redoes it whenever it lowers `H`.

`Spec.prop_of_valid`: with both, each proposition follows from the claims, at `H`, of the
assumptions its premises name (`R.Holds H n` quantifies over the registered shapes).

For a fixed primitive and registry, submit a `CheckedSubmission` containing `u` and its
`Spec P R u` proof to `Standings.submit`. The submitter chooses the honest cost rate
`u.N`. `Standings.ranked` filters by current premise validity and sorts eligible entries
by increasing certified rate. To compare different registries for the same primitive, pass
`[⟨R₁, board₁⟩, ⟨R₂, board₂⟩, …]` to `Standings.rankedTogether`. It checks eligibility
inside each board, then sorts the combined entries by certified rate. Each result retains
its registry and proof. Equal rates tie.

## Attackers with oracles

Propositions about games quantify over `Machine ops`, a machine with `ops` query channels
(cslib-frontier's `runOracle`), run for `time` steps against a stateful oracle handler
`Fin ops × List Bool → StateT σ PMF (List Bool)` (`Machine.runWith`). Its cost is `Machine.cost`,
the same as for attackers on assumptions, whose `descLen` counts the channels
([ASSUMPTIONS.md](ASSUMPTIONS.md)).

## Example

`SigabaNeo.Foundations.OTP.linearLength_spec` proves the one-time pad submission for n-bit
keys and n-bit messages. Correctness holds at every index, the distinguishing advantage
vanishes, and the concrete clock and description length give a tight degree-two cost.

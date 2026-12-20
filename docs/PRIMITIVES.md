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
  [fintypeAlg  : Fintype Alg]
  sig          : Alg → AlgSig
  PropIndex    : Type
  oracles      : List Oracle := []    -- the oracles submissions may use
  prop         : PropIndex → (O : Oracle) → (ℕ → Impl sig O.ops) →
                   (ℕ → OracleImpl O.ops) → Prop
```

A primitive has no cost function: each submission claims the cost of each algorithm. A
requirement speaks about an implementation whose machines have one channel per algorithm of the
oracle `O` the submission uses (the oracles it picked among `oracles`, joined), and about a family
of implementations of `O`. Primitives and problems are written with `sigaba primitive` and
`sigaba problem` ([DSL.md](DSL.md)).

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
  uses : List (Fin P.oracles.length) := []                -- the oracles used
  impl : ℕ → Impl P.sig (Oracle.join (uses.map P.oracles.get)).ops
  deps : P.PropIndex → List (Premise R)  -- names, shapes, size schedules and required strengths
  cost : P.Alg → CostRate                -- the claimed cost of each algorithm

def Spec (P : Primitive) (R : Registry) (u : Submission P R) : Prop :=
  (∀ i, (∀ d ∈ u.deps i, d.Holds) →
    ∀ I : ℕ → OracleImpl u.oracle.ops, u.oracle.Holds I → P.prop i u.oracle u.impl I) ∧
  ∀ a, CostRate.Matches (u.algCost a) (u.cost a)

def Submission.Valid (u : Submission P R) (H : R.Strength) : Prop :=
  ∀ i, ∀ d ∈ u.deps i, d.Valid H
```

`u.algCost a κ` is the cost of algorithm `a`'s machine at `κ`, its oracle queries charged by the
oracles' cost functions (`Machine.costWith`). Submissions are written with `sigaba submission`,
and `SigabaNeo.DSL.Spec u` is `Spec P R u` ([DSL.md](DSL.md)).

A premise names an assumption of the harness's registry `R` ([ASSUMPTIONS.md](ASSUMPTIONS.md)),
so a submission cannot bring its own problem or its own strength. A new assumption that Design AI
introduces is registered first, with its claimed strength, and then named.

The two conditions of validity in Section 3.3 are separate:

1. `Spec P R u` is proven once. It mentions only the registered problems, never the strengths, so
   it stays proven when they are lowered.
2. `Submission.Valid u H` compares each required growth after size substitution with the harness's current strengths `H`. The harness
   redoes it whenever it lowers `H`.

`Spec.prop_of_valid`: with both, each proposition follows from the claims, at `H`, of the
assumptions its premises name (`R.Holds H n` quantifies over the registered shapes), for every
family of oracle implementations satisfying the oracles' properties.

The trusted core never compares submissions. `SigabaNeo/Standings.lean` (outside it) ranks eligible
`CheckedSubmission`s of one primitive by their largest claimed algorithm cost
(`Submission.maxCost`); `Standings.rankedTogether` combines boards of several registries. Equal
costs tie.

## Attackers with oracles

Propositions about games quantify over `Machine ops`, a machine with `ops` query channels
(cslib-frontier's `runOracle`), run for `time` steps against a stateful oracle handler
`Fin ops × List Bool → StateT σ PMF (List Bool)` (`Machine.runWith`). Its cost is
`Machine.costWith c`: `Machine.cost` (as for attackers on assumptions, whose `descLen` counts the
channels, [ASSUMPTIONS.md](ASSUMPTIONS.md)) plus the worst-case total charge `c` of its queries to
the submission's oracles (`Machine.oracleCost`; game oracles are free).

## Example

`SigabaNeo.Foundations.OTP.linearLength_spec` proves the one-time pad submission for κ-bit
keys and κ-bit messages. Correctness holds at every index, the distinguishing advantage
vanishes, and the concrete clock and description length give each algorithm a tight degree-two
cost.

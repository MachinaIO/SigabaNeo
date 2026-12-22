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

`u.algCost a κ` is `Machine.executionCost` with the selected oracles' query prices.
It adds the transition table length to the largest total of executed instructions and
query charges on a single run, across all raw inputs, coins and replies. The clock stops
a run at timeout. An early halt consumes only the instructions that ran.

A [`sigaba problem`](DSL.md#8-problems) declaration names each assumption, parameter
schedule, initial strength and allowed oracle. It generates `X.assumptions` and
`X.registry`. A [`sigaba submission U`](DSL.md#9-submissions) declaration fills every
hole and proves `U.target`. This target is `Submission.Goal P X.assumptions U.data`.
Use `U.1` for `Spec P X.registry U.data` and `U.2` for
`U.data.Valid (Registry.initial X.assumptions)`.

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

## Examples

The [one-time pad](../SigabaNeoStd/Foundations/OTP.lean) uses the same tape machines
for two primitives. Both problems set `p := fun κ ↦ params κ κ`, so a key and a
message each have κ bits at index κ.

| Problem | Submission | Security requirement |
| --- | --- | --- |
| `OTP.LinearShannon` | `OTP.ShannonPad` | Perfect secrecy (`ShannonCipher`) |
| `OTP.LinearCipher` | `OTP.LinearPad` | Semantic security (`Cipher`) |

Both submissions prove correctness at every index and need no assumptions.
The distinguishing advantage is zero in both games. Encryption and decryption
each have tight quadratic worst-case execution cost. The maximum includes
long raw inputs that consume the full clock during loading.

The [polynomial hash problems](../SigabaNeoStd/Foundations/PolyUHF.lean) fill
the primitive's `p` slot with [`Binary.params`](../SigabaNeoStd/Foundations/PolyUHF/Hash.lean).
At every positive index κ the field is GF(2^κ). A digest and a block each have
κ bits. A message can have any number of whole blocks from zero through κ.
At κ = 0 the field is GF(2) and the only valid message is empty.

| Problem | Submission | Key at κ ≥ 1 | Probability bound |
| --- | --- | --- | --- |
| `UniversalHash` | `PolynomialHash` | κ bits | Collision ≤ κ / 2^κ |
| `PairwiseHash` | `PolynomialPUF` | 2κ bits | Adaptive prediction ≤ (κ + 1) / 2^κ |

Both hashes start with t = 1 and update t ← tx + a for each block a. The
universal hash returns t. The pairwise unpredictable hash uses the second
half of its key as an independent pad y and returns xt + y. Its game lets
the adversary see one digest before choosing a different message and guessing
its digest. Both proofs are unconditional. `Binary.eps_negligible` proves
negligibility for the actual rational bounds in the two problems.

The [nine-tape machine](../SigabaNeoStd/Foundations/PolyUHF/Machine.lean)
stores one feedback word for the chosen field basis at each index. Its
transition table is charged. The primitive encodes all admissible lengths
in unary, so the parameter word already has Θ(κ³) bits. The quadratic frame
reader gives a degree-six clock, while the field computation contributes at
most degree five. Both submissions prove tight Θ(κ⁶) worst-case execution
cost for these machines. A sufficiently long raw input can spend the full
clock in the loader.

The generic lemmas `epsUHF_spec` and `epsPUF_spec` remain available for
implementations with a fixed Mersenne prime.

```lean
import SigabaNeoStd.Foundations.PolyUHF
open SigabaNeo.Foundations.PolyUHF

example : PolynomialHash.target := PolynomialHash
example : PolynomialPUF.target := PolynomialPUF
```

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
  vocabulary   : ℕ := 1               -- the version of the circuit language
```

A primitive has no cost function: the costs of a submission are computed from its implementation
circuit ([CIRCUIT.md](CIRCUIT.md)). A requirement speaks about an implementation whose programs have one
channel per algorithm of the oracle `O` the submission uses (the oracles it picked among
`oracles`, joined), and about a family of implementations of `O`. Primitives and problems are
written with `sigaba primitive` and `sigaba problem` ([DSL.md](DSL.md)).

The [obfuscation project](../AdvancedCryptography/README.md#obfuscation) defines
[ideal obfuscation](../AdvancedCryptography/Obfuscation/IdealObfuscation.lean) with a mediated
oracle and [strong XiO](../AdvancedCryptography/Obfuscation/StrongXiO.lean) in the plain model.

The [predicate-encryption primitive](../SigabaNeoStd/Primitives/PredicateEncryption.lean) takes separate targets
for correctness and weak attribute hiding. [`GrowingBranchingPE`](../AdvancedCryptography/PE/GrowingBranchingPE.lean)
fixes both targets to `growth(2 ^ κ)` and chooses read-once branching programs with a
canonical table encoding.

The types of the variables are not fixed: every variable is a bit string. A primitive fixes an
encoding only for the variables its propositions read (for PE: attributes, predicates, messages),
and the implementation chooses the others (keys, ciphertexts).

**Implementations.** `Impl sig ops` gives a `Program ops` for each algorithm, and a proof that each
algorithm whose signature takes no randomness is `Deterministic` (it calls no randomized Component). A
`Program ops` ([`Program.lean`](../SigabaNeo/Trusted/Program.lean)) is one algorithm of an
implementation circuit at one index `κ`, with `ops` oracle channels: an `oracle` node named `"i"`
queries channel `i`. It is the only model of computation: algorithms of primitives, attackers
([ASSUMPTIONS.md](ASSUMPTIONS.md)) and reductions are all circuit programs. Internal parameters
chosen by the implementation (a lattice dimension, say) are named sizes of the circuit, functions
of `κ`.

**Running an algorithm.** `Impl.run impl a pw xs` runs the program on the word
`encodeTuple (pw :: xs)`, where `encodeTuple` is cslib-frontier's `encList encBits` (each variable
framed, then concatenated), and decodes the output word with `decodeTuple (sig a).outputs.length`.
The word enters and leaves the circuit through word ports (buffers of fixed-width elements,
optionally followed by a length element; see `Program.lean`). A run that fails, or a malformed
output word, decodes to empty variables. Use `pw = P.encodeParams n` at index `n`.

## Submissions and `Spec`

```lean
structure Submission (P : Primitive) (R : Registry) where
  uses  : List (Fin P.oracles.length) := []   -- the oracles used
  circuit : Implementation                      -- one algorithm per algorithm of the primitive
  deps  : P.PropIndex → List (Premise R)      -- names, shapes, size schedules and required strengths
  paper : Paper.Book circuit (Oracle.join (uses.map P.oracles.get)).ops
  circuits : Circuit.Direct.Family

def Spec (P : Primitive) (R : Registry) (u : Submission P R) : Prop :=
  (u.circuit.Valid ∧ u.Matches ∧ u.Realized) ∧ ∃ h : u.Deterministic,
    ∀ i, (∀ d ∈ u.deps i, d.Holds) →
      ∀ I : ℕ → OracleImpl u.oracle.ops, u.oracle.Holds I → P.prop i u.oracle (u.impl h) I

def Submission.Valid (u : Submission P R) (H : R.Strength) : Prop :=
  ∀ i, ∀ d ∈ u.deps i, d.Valid H
```

At index `κ`, algorithm `a` is the program `⟨u.circuit, (P.sig a).name, κ⟩` (`Submission.program`).
`u.Realized` equates each submitted NAND network's free interaction with
its named source program on every input, including helper algorithms.
`u.Matches` checks the vocabulary version and the presence of every primitive algorithm.
`u.circuit.Valid` is the decidable check of the generic circuit rules, and `u.Deterministic` says that
the algorithms whose signatures take no randomness call no randomized Component; both default to
`by decide` in the DSL.

Each `sigaba submission` includes two `costs` blocks with a formula and a proof
of the exact NAND count for every submitted network. The DSL emits `U.costs`.
The source circuit also determines symbolic work,
latency and Component sum. See [CIRCUIT.md](CIRCUIT.md).

A [`sigaba problem`](DSL.md#8-problems) declaration names the allowed assumptions and
oracles. An assumption may have an explicit strength or a [ledger-managed schedule](ASSUMPTIONS.md).
The problem generates `X.assumptions` and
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

[Standings](../SigabaNeoStd/Circuit/Asymptotic.lean) ranks eligible checked submissions
for one primitive by their certified NAND cost functions, compared
lexicographically in an explicit priority order. `Standings.rankedTogether`
combines boards across registries. Both functions return `some` with a stable
order when all neighboring comparisons succeed. Unresolved comparisons of
[public dimensions](CIRCUIT.md#rounded-public-dimensions) return `none`.

## Attackers with oracles

Propositions about games quantify over `Program ops`, a circuit program with `ops` query channels,
run against a stateful oracle handler `Fin ops × List Bool → StateT σ PMF (List Bool)`
(`Program.runWith`). Its cost is `Program.costWith c`: `Program.cost` (as for attackers on
assumptions, [ASSUMPTIONS.md](ASSUMPTIONS.md)) plus the charges of its queries to the submission's
oracles (`Program.queryCost`: each oracle node pays the largest charge `c` of a query of at most
its number of bits, every loop at its full count; game oracles are free).

## Examples

| Submission | Correctness without a hardness premise | Security requirement and premise |
| --- | --- | --- |
| [Regev](../SigabaNeoStd/Lattices/PKE/Regev.lean) for [`BitPKE`](../SigabaNeoStd/Lattices/PKE/BitPKE.lean) | Zero decryption error at every index | IND-CPA in the shared random oracle model, assuming decision LWE at `parameters κ` |
| [ExpLUT](../AdvancedCryptography/PE/ExpLUT.lean) for [`GrowingBranchingPE`](../AdvancedCryptography/PE/GrowingBranchingPE.lean) | For authorized predicates, `Pr[DecryptionError] ≤ 1 / t` with `t = growth(2 ^ κ)` | Weak attribute hiding without an external oracle, assuming circular Ring-LWE at `Regime.regime Sw` |

Both security requirements use `DecisionHard` at `growth(2 ^ κ)`, which relates adversary
cost to squared distinguishing advantage. Each submission requests `growth(2 ^ (32 * κ))` at size `κ`
for its own hardness premise. See the [verification commands](../README.md#check-the-circuit-submissions).

[`PolyMul`](../SigabaNeoStd/Circuit/Examples/PolyMul.lean) shows two implementation circuits of one
product and the metrics that separate them.

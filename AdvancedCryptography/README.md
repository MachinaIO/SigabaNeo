# AdvancedCryptography

This package contains functional encryption, obfuscation primitives and a predicate-encryption
project.
Build the core with `lake build` at the repository root, then run `lake build` in this
directory. The packages share the core's dependencies (`packagesDir = "../.lake/packages"`).

## Functional encryption

Import [`FE`](FE.lean) for `SigabaNeo.Primitives.FE`. A problem specifies `Msg`, `Out`
and a function class `Func ⊆ Msg → Out` at each security index κ. Randomized `setup`
returns an encryption key `ek` and a master secret `msk`. Randomized `enc(ek, x)` and
`keyGen(msk, f)` produce a ciphertext `ct` and a functional key `fsk`. Keys and ciphertexts
are bit strings. Deterministic `dec(fsk, f, ct)` should return `f x`.

The `publicKey : Bool` slot selects the adversary's initial input. In public-key mode
(`true`) the adversary receives `encodeTuple [pw, ek]` and can encrypt locally. In
secret-key mode (`false`) it receives `encodeTuple [pw, []]`. In both modes the challenger
encrypts with `ek` once. There is no separate encryption oracle.

Two [`FE.QueryBound`](FE/Params.lean) slots, `pre` and `post`, independently limit key
requests before and after the challenge. Repeated requests count. Every algorithm
receives the public word `pw` encoding the unary tuple `(κ, Qpre, Qpost)`.

| Policy | Maximum queries in this phase | Public unary value Q |
|---|---|---|
| `.zero` | 0 | 0 |
| `.apriori q` or `.aprioriConst n` | `q κ` or the constant `n` | The same limit |
| `.growth t` | `⌊t.bound 0 κ⌋` | 0 |

Use `.growth` for collusion resistance without giving the scheme an a priori limit.
The game can enforce a polynomial limit such as `growth(κ ^ 3)` or a security target
such as `growth(2 ^ κ)`.

* **Correctness** bounds the decryption error on any chosen pair `(x, f)` by
  `1 / correctness.t` in the [asymptotic DSL sense](../docs/DSL.md#51-forms).
* **Adaptive indistinguishability** requires every function queried before or after the
  challenge to agree on both challenge messages. A disagreement or excess request makes
  the adversary inadmissible. `DecisionHard` compares cost with squared distinguishing
  advantage at `indistinguishability.t`. Choose fixed-width messages if encryption reveals
  message length.
* **Sublinear compactness** bounds encryption cost including oracle charges and every
  ciphertext length supported by setup followed by encryption with shared oracle history.
  A single constant `c` bounds both by
  `c · (κ + Qpre + Qpost + |bits x| + 1)^d · (S(κ) + 1)^γ`, where `0 ≤ γ < 1`.

Encryption takes no function input, so `S(κ)` is the maximum description length
`bitWidth (Func κ).Desc`. Use a bounded description space at each κ. The natural-number
supremum returns zero for unbounded lengths. For polynomial-size classes, fix `γ` and
`d` so the entire bound grows more slowly than `S`.

The [regression tests](FE/Tests/FE.lean) check both key modes, adaptive queries and
compactness. With one-bit messages, no a priori limits, `S(κ) = (κ + 2)^4 − 1`, `γ = 1/2`
and `d = 1`, the bound is exactly `c · (κ + 2)^3`. Choosing `d = 2` would allow linear
cost in `S`.

## Obfuscation

Import [`Obfuscation.IdealObfuscation`](Obfuscation/IdealObfuscation.lean) for
`SigabaNeo.Primitives.IdealObfuscation`. It uses a mediated oracle and a simulator with
black-box access to the submitted program.

Import [`Obfuscation.StrongXiO`](Obfuscation/StrongXiO.lean) for
`SigabaNeo.Primitives.StrongXiO`. This plain-model primitive follows Definitions 3.13 and 3.14
of [Kitagawa, Nishimaki and Tanaka](https://eprint.iacr.org/2017/361).
The problem fixes the [circuit descriptions and the obfuscation length](Obfuscation/StrongXiO/Params.lean),
a constant `0 ≤ γ < 1` and the targets of the two games. The submission supplies two
algorithms in one circuit. Randomized `Obf(1^κ, C)` produces a public obfuscation `c` in a
format of its choice, and deterministic `Eval(1^κ, c, x)` returns the output.
In `EvaluationError` the adversary chooses `x` after seeing `c`, and `Functionality` bounds the
error probability by `1 / t`. `Indistinguishability` is `DecisionHard` for `LeftRight`, where
the adversary submits two circuits of equal gate count and equal function and receives an
obfuscation of one of them. All circuits use the full binary basis. The cost of `Obf` is
at most `2^(γ·n) · poly(κ, |C|)`, where `n` counts input bits and `|C|` counts gates, and the
cost of `Eval` is polynomial in the length of its input.
Import [`Obfuscation.StrongXiO.Lemmas`](Obfuscation/StrongXiO/Lemmas.lean) for proof lemmas.

## Predicate encryption

This package uses the [predicate-encryption primitive](../SigabaNeoStd/Primitives/PredicateEncryption.lean)
from Std. It contains the problem
[`GrowingBranchingPE`](PE/GrowingBranchingPE.lean) and the [ExpLUT submission](PE/ExpLUT.lean).

The [ExpLUT implementation](PE/ExpLUT/) defines the table parser, parameter
schedule and [reduction machines](PE/ExpLUT/Impl/). It imports
[word operations](../SigabaNeoStd/Circuit/Ops/), [ring operations](../SigabaNeoStd/Circuit/RingOps/),
[tape programs](../SigabaNeoStd/Machines/ComponentMachine/) and
[execution lemmas](../SigabaNeoStd/Circuit/Run/) from Std.
The [ExpLUT word layout](PE/ExpLUT/RunLayout.lean) gives key generation,
encryption, decryption and the reduction a shared definition of the column
indices and offsets in the public key, ciphertext and secret key.

The [ExpLUT construction](PE/ExpLUT/Paper.lean) derives the parameter schedule and gives
typed calculations for setup, encryption, key generation, decryption and simulation.
The key generation and decryption pages quantify over positive sizes. See
[Generating and checking the paper](../docs/PAPER.md) for the PDF, HTML and verifier commands.

### The primitive

`PredicateEncryption` requires correctness and weak attribute hiding (Definition 3.3 of
Brakerski–Tsabary–Vaikuntanathan–Wee, ePrint 2017/795) for a predicate class `Pred`.
A predicate authorizes an attribute `x` when it evaluates to `true` on `x`.
The adversary selects `x` before receiving the public key. It can request keys only for
predicates that do not authorize `x` and make one challenge query on a message of its choice.
The challenge is either a real encryption or the output of a simulator given the public key.

### The problem

At index `κ`, `GrowingBranchingPE` fixes a one-bit message and an attribute of `κ` bytes
(`Growing.Attribute κ`), encoded in order, most significant bit first.
The [branching programs](PE/GrowingBranchingProgram.lean) have a fixed positive width
`Growing.width`. At `κ = n + 1` there are `n` transition layers and one output layer,
each reading a fresh byte. At `κ = 0`
the program is a constant bit. The predicate negates the program output, so a program
authorizes `x` exactly when it outputs `false`. The canonical [table encoding](PE/GrowingBranchingEncoding.lean)
is injective (`Growing.tableWord_injective`).

Both requirements use `t = growth(2 ^ κ)`. Correctness bounds the decryption error for
authorized predicates by `1 / t`. Weak attribute hiding uses `DecisionHard`, which bounds
the adversary's squared distinguishing advantage relative to its cost. Both bounds are
[asymptotic](../docs/DSL.md#51-forms).

The problem allows the frozen `CircularRingLWE` and `RingLWE` assumptions with a regime
chosen by the submission. It sets no local hardness rate for either assumption.

### Supporting modules

* [`PE.Universe`](PE/Universe.lean): `PE.Universe` (attributes, messages and their encodings,
  whose `HasBits` instances the problem uses through `Growing.univ κ`), the experiment channels
  `PE.selectOp`, `PE.keyGenOp`, `PE.challengeOp`, and `PE.decode`, `PE.encOpt`.
* [`PE.BranchingProgram`](PE/BranchingProgram.lean): symbol widths, `symbolBits` and the
  message encoding `encMsg`; [`LayeredProgram`](PE/Utils/BranchingProgram/Layered.lean).
* [`PE.Utils.Game`](PE/Utils/Game): the attribute-hiding experiment with an abstract challenger
  secret (`Generic`), eager setup, coins, one setup and stopping at the first bad query.
  [Attribute hiding](PE/Utils/Game/AttributeHiding.lean) and
  [correctness](PE/Utils/Game/Correctness.lean) relate the primitive's games to
  arbitrary predicate-encryption implementations without oracles.

### ExpLUT

The [`explut` circuit](PE/ExpLUT/Circuit.lean) supplies `setup`, `enc`, `keyGen`, deterministic
`dec` and the simulator `Sim`. It uses no external oracle and sets `Sw` to `Growing.width`.
The [run specifications](PE/ExpLUT/Spec.lean) describe the samplers. Key generation draws a finite Gaussian
perturbation on all coordinates and corrects the syndrome with the gadget trapdoor.
[The distribution proof](PE/ExpLUT/MP12/Finite.lean) applies the
[finite MP12 sampler theorem](../SigabaNeoStd/Lattices/Trapdoor/MP12/FiniteRing.lean)
to both the real and simulated trapdoor. The simulator samples a ciphertext
independently of its input using the circuit's ring sampler.
The [umbrella module](AdvancedCryptography.lean) imports [`PE.ExpLUT`](PE/ExpLUT.lean).
The separately built [GPU certificate](PE/ExpLUT/GPU.lean) proves the same
interaction for all five algorithms and every index. See the [runtime and
execution model](../docs/GPU.md#explut-on-runtime-ptx) for its scope and resource requirements.

- [Correctness](PE/ExpLUT/Correct.lean) has no hardness premise. Every key in the
  support satisfies the key equation and coefficient bound, including when a scalar
  sampler exhausts its tape and returns zero. The [decryption failure probability](PE/ExpLUT/CorrectLaws.lean)
  is zero. The [security reduction](PE/ExpLUT/MP12/KeySplit.lean) charges the
  statistical error of key sampling for each query.
- [Weak attribute hiding](PE/ExpLUT/MP12/Hiding.lean) uses only circular Ring-LWE at
  [`Regime.regime Sw`](PE/ExpLUT/Regime.lean), size `κ` and strength
  `growth(2 ^ (32 * κ))`. The [reduction circuit](PE/ExpLUT/Efficient.lean) simulates
  the experiment with the adversary's key and challenge queries.
  Its [cost bound](PE/ExpLUT/ReductionCost.lean) is
  `c (κ + 1)^d (A.cost + 1)^12` for constants `c` and `d` independent of the index and
  adversary. The exponent 12 bounds the dependence on adversary cost. The degree in
  `κ` is existential.

### Certified NAND counts

The [submission](PE/ExpLUT.lean) lists `setup`, `enc`, `keyGen`, `dec` and `Sim`
in `costs` and proves each count by name inside `proof`. The five formulas
share `nandParameters := NAND.parameters`.
The generated `AdvancedCryptography.ExpLUT.costs` theorem certifies the
[gate formulas](PE/ExpLUT/NandCosts/Formula.lean) for the five submitted
schedules. [The lemma `gateCosts_for_pos`](PE/ExpLUT/NandCosts.lean) proves
exact counts for every positive width and index. Each count includes the expanded kernels and every
installed loop iteration. The simulator has its own row.

For fixed positive width `S`, let `b = ⌈log₂(256S)⌉`, `W = 2^b`,
`N = 2^(b + 1 + 4⌈log₂(κ + 1)⌉)` and `P = 1024((b + 16)(κ + 1))² − 1`.
The table groups terms of highest order. The scorer also retains the lower
terms of every row.

| Algorithm | Terms of highest order | Order in κ |
| --- | --- | --- |
| `setup` | 66 N³ P⁴ | Θ(κ²⁰) |
| `enc` | 352 κ N² P⁵ | Θ(κ¹⁹) |
| `keyGen` | 66 W N³ P⁴ | Θ(κ²⁰) |
| `dec` | 528 κ W N² P⁵ | Θ(κ¹⁹) |
| `Sim` | 32 κ N P⁴ | Θ(κ¹³) |

The [public dimensions](PE/ExpLUT/NandCosts/Parameters.lean) share the
[circuit's bit lengths](PE/ExpLUT/Dims/Lengths.lean) and use
`Kpred = P`, `rotations = W − 1` and `layers = κ − 1`. The parser uses
`Wl = 1 + ⌈log₂(Ein + Kin + Din)⌉` for the three input lengths. These
definitions preserve rounding and keep `S` symbolic.

From the repository root, extract the full expressions and choose an
algorithm priority order.

```sh
./bin/sigaba circuit cost --project AdvancedCryptography --module PE.ExpLUT \
  --submission AdvancedCryptography.ExpLUT --json > explut-cost.json
./bin/sigaba circuit score explut-cost.json --order setup,enc,keyGen,dec,Sim --json
```

The [NanoClimb guide](../experiments/nanoclimb/README.md#explut) uses the
same order. A search can choose a different order at initialization.

### Verification

From the repository root, use the module that declares the submission theorem.

```sh
./bin/sigaba verify --project AdvancedCryptography --module PE.ExpLUT \
  --theorem AdvancedCryptography.ExpLUT --jobs 4 --timeout 21600 --json > explut-verdict.json
```

This checks the submission against its declared problem. The command supplies no
[reviewed problem reference](../docs/VERIFICATION.md) and leaves
[ledger eligibility](../docs/ASSUMPTIONS.md) unchecked. The hardness rate is a premise.
The theorem gives no concrete security estimate.

To display this result together with the implementation circuit and the requirements it satisfies,
run the following from the same checkout. The report command checks the declaration names.
Keep the verdict with its original sources, as generating a report does not repeat verification.

```sh
./bin/sigaba circuit report --project AdvancedCryptography --module PE.ExpLUT \
  --submission AdvancedCryptography.ExpLUT --verdict explut-verdict.json --out out/explut
```

The report evaluates the opaque positive width to its current executable value, `S = 1`.
The proofs use `Growing.width` and its positivity. They do not assume an equality to one.

## Standings

[Standings](../SigabaNeoStd/Circuit/Asymptotic.lean) rank eligible submissions by the
certified NAND formulas in the chosen algorithm order. The submission theorem
and its [independent verification](../docs/VERIFICATION.md) remain separate.

# AdvancedCryptography

This package contains functional encryption, obfuscation primitives and a predicate-encryption
project.
Build the core with `lake build` at the repository root, then run `lake build` in this
directory. The packages share the core's dependencies (`packagesDir = "../.lake/packages"`).

## Functional encryption

Import [`FE`](FE.lean) for `SigabaNeo.Primitives.FE`. A problem supplies `Msg`, `Out` and
`Func ⊆ Msg → Out` at each security index κ. A `FunctionClass` specifies the encodings of
function descriptions and their meaning. Randomized `setup` produces an encryption key
`ek` and a master secret `msk`. Randomized `enc(ek, x)` encrypts a message and randomized
`keyGen(msk, f)` issues a functional key. Keys and ciphertexts are bit strings.
Deterministic `dec(fsk, f, ct)` receives the description too and should return `f x`.

The `publicKey : Bool` slot controls the adversary's initial input in the distinguishing
game. Write `pw` for the public parameters. In public-key FE (`publicKey := true`), the
adversary receives `encodeTuple [pw, ek]` and can encrypt locally. In secret-key FE
(`publicKey := false`), it receives `encodeTuple [pw, []]`. The challenger uses the real
`ek` for the challenge in both modes. The game has no separate encryption oracle.

The problem must fix two independent [`FE.QueryBound`](FE/Params.lean) slots, `pre` and
`post`. Each counts key requests in its own phase, including repeated requests for the
same function. A request above the limit makes the adversary inadmissible. The challenge
starts the post-challenge phase with a fresh count. If there is no challenge, all requests
count against `pre`.

| Policy | Maximum queries in this phase | Public unary value Q |
|---|---|---|
| `.zero` | 0 | 0 |
| `.apriori q` or `.aprioriConst n` | `q κ` or the constant `n` | The same limit |
| `.growth t` | `⌊t.bound 0 κ⌋` | 0 |

Every algorithm receives the framed tuple of unary values `(κ, Qpre, Qpost)`.
The two bound fields are present even when empty. For example,
[`OnePreKeyFE`](FE/Tests/OnePreKeyFE.lean) is a secret-key problem permitting one
functional key before the challenge and none afterwards.

For collusion resistance without an a priori limit supplied to the scheme, use `.growth`.
Choose a polynomial query bound such as `.growth growth(κ ^ 3)` or allow queries up to
the security target with `.growth growth(2 ^ κ)`. The game enforces the specified bound
at zero slack in each phase. The public-key examples use this exponential target.
[`GrowingPostKeysFE`](FE/Tests/GrowingPostKeysFE.lean) permits up to `2 ^ κ` requests only
after the challenge. [`QuarticFE`](FE/Tests/QuarticFE.lean) permits that many in each phase.

* **Correctness** bounds the decryption error for an adversary-chosen pair `(x, f)` by
  `1 / correctness.t` in the [asymptotic DSL sense](../docs/DSL.md#51-forms).
* **Adaptive indistinguishability** uses the single-challenge agreement condition of Boneh,
  Sahai and Waters (2011). In public-key mode this gives the IND-CPA game. In either mode
  the adversary can request functional keys before and after its challenge. The challenge
  checks every previously requested function on both messages.
  Each later key request checks the stored pair. A disagreement makes the adversary
  inadmissible. The challenge returns an encryption of the left or right message.
  `DecisionHard` compares adversary cost with squared distinguishing advantage at
  `indistinguishability.t`. The game allows any pair in the message space. Choose a
  fixed-width encoding when the scheme reveals message length.
* **Sublinear compactness** bounds both the encryption program's cost (including oracle
  charges) and the bit length of every ciphertext obtainable by running setup and then
  encryption with its encryption key and shared oracle history. A single natural constant
  `c` works for every κ, message and supported outcome. The bound is
  `c · (κ + Qpre + Qpost + |bits x| + 1)^d · (S(κ) + 1)^γ`, with `0 ≤ γ < 1`.
  Only a priori limits increase the polynomial overhead. The added one keeps the
  factor positive even for zero-bit descriptions.

Encryption has no function input. For classes of mixed sizes, `S(κ)` is the maximum
encoded description length (`bitWidth (Func κ).Desc`), so adding a short description
does not shrink the budget. Use a bounded description space at each κ. The natural-number
supremum used by `bitWidth` returns zero for an unbounded set of lengths.

For polynomial-size classes, fix both `sublinearCompactness.γ` and `sublinearCompactness.d`.
Choose them so the entire bound, including the a priori limits, grows more slowly
than `S` if strict savings are intended.
For instance, [`QuarticFE`](FE/Tests/QuarticFE.lean) has one-bit messages,
`S(κ) = (κ + 2)^4 − 1`, `γ = 1/2` and `d = 1`, giving exactly `c · (κ + 2)^3`.
Allowing `d = 2` would already permit linear cost in `S`. A problem can leave either
exponent open with `:= ?` when any fixed choice suffices, for example with polynomial
message lengths, polynomial a priori limits and superpolynomial `S`.

[`FE.Lemmas`](FE/Lemmas.lean) supplies a plain-model pointwise correctness rule and
compactness characterizations with and without external oracles. The
[tests](FE/Tests/FE.lean) check the generated games and resource bounds. The example
problem leaves the implementation open.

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

The [ExpLUT implementation](PE/ExpLUT/) includes its own [machines](PE/ExpLUT/Impl/)
and uses the shared [circuit transformations](../SigabaNeoStd/Circuit/OracleXf/) and
[operations](../SigabaNeoStd/Circuit/Ops.lean) from Std.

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

### ExpLUT

The [`explut` circuit](PE/ExpLUT/Circuit.lean) supplies `setup`, `enc`, `keyGen`, deterministic
`dec` and the simulator `Sim`. It uses no external oracle and sets `Sw` to `Growing.width`.
The [run specifications](PE/ExpLUT/Spec.lean) describe the samplers and the single
attempt at box rejection during key generation. The simulator samples a ciphertext
independently of its input using the circuit's ring sampler.
The [umbrella module](AdvancedCryptography.lean) imports [`PE.ExpLUT`](PE/ExpLUT.lean).

- [Correctness](PE/ExpLUT/Correct.lean) has no hardness premise. The error analysis counts
  a rejected key proposal as a failure.
- [Weak attribute hiding](PE/ExpLUT/Hiding.lean) uses only circular Ring-LWE at
  [`Regime.regime Sw`](PE/ExpLUT/Regime.lean), size `κ` and strength
  `growth(2 ^ (32 * κ))`. The [reduction circuit](PE/ExpLUT/Efficient.lean) simulates
  the experiment with the adversary's key and challenge queries.
  Its [cost bound](PE/ExpLUT/ReductionCost.lean) is
  `c (κ + 1)^d (A.cost + 1)^12` for constants `c` and `d` independent of the index and
  adversary. The exponent 12 bounds the dependence on adversary cost. The degree in
  `κ` is existential.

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

[Standings](../SigabaNeo/Standings.lean) compare circuit metrics separately from the submission theorem.

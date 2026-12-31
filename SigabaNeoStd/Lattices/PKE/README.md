# One-bit public-key encryption in five DSL declarations

The [primitive](../../Primitives/PublicKeyEncryption.lean) describes the interface and games. The [problem](BitPKE.lean)
fixes the security target and names the allowed assumption and oracle. The other two
declarations, [decision LWE](../LWE.lean) and the
[random oracle](../../Oracles/RandomOracle.lean), are reusable library definitions. The
fifth, [a submission](Regev.lean) that fills the holes with a Regev scheme and proves
its own target, is an implementation circuit ([docs/CIRCUIT.md](../../../docs/CIRCUIT.md)) in
[`Regev`](Regev), with its [algebra](Regev/Scheme.lean).

Build the problem with `lake build SigabaNeoStd.Lattices.PKE.BitPKE`. To inspect the
declarations, put this block in `Example.lean` and run `lake env lean Example.lean`.

```lean
import SigabaNeoStd.Lattices.PKE.BitPKE

open SigabaNeo SigabaNeo.Primitives SigabaNeo.Lattices.PKE SigabaNeo.Lattices.PKE.BitPKE

#sigaba_show PublicKeyEncryption
#sigaba_show Lattices.LWE
#sigaba_show Oracles.RandomOracle
#sigaba_show BitPKE
```

## What each declaration specifies

| Declaration | Choice |
| --- | --- |
| [`PublicKeyEncryption`](../../Primitives/PublicKeyEncryption.lean) | Types for keys, messages and ciphertexts, the three algorithms, a decryption error game and a single adaptive left-or-right challenge. The primitive is independent of all oracles and assumptions. |
| [`BitPKE`](BitPKE.lean) | Messages are Booleans. The error bound is zero at every index. The IND-CPA target is `growth(2 ^ κ)`. The problem lists the allowed assumptions (`Lattices.LWE` over `LWERegime`, without fixing a local `strength`) and oracles and leaves the wire types and `implementation := ?` to the submission. It states no algorithm costs. |
| [`LWE`](../LWE.lean) | The game at a concrete parameter. `BitPKE` allows any `r : LWERegime` (`p := r.params κ`) via `DSL.HasRegime`. |
| [`RandomOracle`](../../Oracles/RandomOracle.lean) | Public `Hash` and private `Program` share a table. [`holds_lazySampling`](../../Oracles/RandomOracle/Implementation.lean) certifies the canonical implementation at every output length. |

The declarations have no external arguments. `LWE` declares a slot
`p : Params` (associated with `LWERegime` via `DSL.HasRegime`), and `RandomOracle` declares
`ℓ : ℕ → ℕ`. In the problem, `Lattices.LWE` allows any `LWERegime` without fixing an inline
`strength`, and `RO` sets `ℓ := matrixBits`.

Read a `?` in the problem as a slot for the submission to fill. `PK SK CT := ?` leaves
the three wire types open, and `implementation := ?` asks for one implementation circuit
with an algorithm for each of `KeyGen`, `Enc` and `Dec`. A submission chooses its oracles
among the allowed ones, for example `oracles := [RO]`, so its circuit can query `Hash`
through `oracle` nodes. The [submission](Regev.lean) gives all three NAND counts as
functions of `κ` in its first `costs` block. Its second block checks the formulas against
the [physical schedules](Regev/NandCosts.lean). Source work, latency and Component sum
are computed from the circuit.

**What is assumed?** The problem declares no assumption strength; instead, the submission
supplies [`Regev.Regime.regime`](Regev/Regime.lean) and requests the premise needed by its
reduction (`INDCPA assumes LWE (regime := Regime.regime) with growth(2 ^ (32 * κ))`).
Eligibility against attack-derived bounds (`effectiveStrength`) is verified independently by
`sigaba verify --ledger` using `AssumptionLedger`.

## The Regev scheme

[Parameters.lean](BitPKE/Parameters.lean) sets the dimension, the coefficient width,
the modulus and the row count as functions of `κ`; the extra rows supply entropy for the
leftover hash lemma. The [algebra](Regev/Scheme.lean) of one-bit Regev encryption works
with the expanded key: KeyGen names a random matrix by a seed queried in the random oracle
and publishes the seed with a noisy product; Enc returns a random binary combination of the
rows with the message in the high bit; Dec reads that bit. [Noise](Regev/Noise.lean)
samples centered binomial errors, [Leftover](Regev/Leftover.lean) proves statistical
hiding with a uniform public key, and [Registry](Regev/Registry.lean) identifies the
exact distributions and wire format of the LWE game. The [implementation circuit](Regev/Circuit.lean)
uses these parameters. The [submission](Regev.lean) proves correctness and
derives IND-CPA from the decision premise using the [reduction](Regev/Reduction.lean).

The submission selects `paper := Regev.Paper.book` from [Regev/Paper.lean](Regev/Paper.lean).
It uses the parameters of [BitPKE](BitPKE/Parameters.lean) and the three
[run laws](Regev/Run.lean) to relate the displayed calculations to the circuit, including
the final oracle state. [Writing and checking a construction](../../../docs/PAPER.md)
shows how to generate the PDF and compare its TeX with the verified formulas.

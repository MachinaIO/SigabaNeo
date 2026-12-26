# One-bit public-key encryption in five DSL declarations

The [primitive](PKE.lean) describes the interface and games. The [problem](PKEBit.lean)
fixes the security target and names the allowed assumption and oracle. The other two
declarations, [decision LWE](../Lattices/LWE.lean) and the
[random oracle](../Foundations/RandomOracle.lean), are reusable library definitions. The
fifth, [a submission](Regev/Submission.lean) that fills the holes with a Regev scheme and proves
its own target, is an implementation graph ([docs/GRAPH.md](../../docs/GRAPH.md)) in
[`Regev`](Regev); its algebra lives in [`RegevPKE`](RegevPKE).

Build the problem with `lake build SigabaNeoStd.Examples.PKEBit`. To inspect the
declarations, put this block in `Example.lean` and run `lake env lean Example.lean`.

```lean
import SigabaNeoStd.Examples.PKEBit

open SigabaNeo SigabaNeo.Examples SigabaNeo.Examples.RegevPKE

#sigaba_show PublicKeyEncryption
#sigaba_show Lattices.LWE.Game
#sigaba_show Foundations.RandomOracle
#sigaba_show BitPKE

#check premise_iff
```

## What each declaration specifies

| Declaration | Choice |
| --- | --- |
| [`PublicKeyEncryption`](PKE.lean) | Types for keys, messages and ciphertexts, the three algorithms, a decryption error game and a single adaptive left-or-right challenge. The primitive is independent of all oracles and assumptions. |
| [`BitPKE`](PKEBit.lean) | Messages are Booleans. The error bound is zero at every index. The IND-CPA target is `growth(2 ^ κ)`. The problem lists the allowed assumptions and oracles and leaves the wire types and `implementation := ?` to the submission. It states no algorithm costs. |
| [`LWE.Game`](../Lattices/LWE.lean) | The game at a concrete parameter. `BitPKE` applies it to [`parameters κ`](RegevPKE/Parameters.lean). |
| [`RandomOracle`](../Foundations/RandomOracle.lean) | Public `Hash` and private `Program` share a table. [`holds_lazySampling`](../Foundations/RandomOracle/Implementation.lean) certifies the canonical implementation at every output length. |

The declarations have no external arguments. `LWE.Game` declares a slot
`p : Params`, and `RandomOracle` declares `ℓ : ℕ → ℕ`. In the problem, `DLWE`
sets `p := parameters κ` and `RO` sets `ℓ := matrixBits`. Both are required.

Read a `?` in the problem as a slot for the submission to fill. `PK SK CT := ?` leaves
the three wire types open, and `implementation := ?` asks for one implementation graph
with an algorithm for each of `KeyGen`, `Enc` and `Dec`. A submission chooses its oracles
among the allowed ones, for example `oracles := [RO]`, so its graph can query `Hash`
through `oracle` nodes. Its costs are not declared: the work, latency and IR sum of each
algorithm are computed from the graph.

**What is assumed?** The problem assigns the LWE family the initial rate
`growth(2 ^ (32 * κ))`. A submission requests that rate with `INDCPA assumes DLWE`.
`premise_iff` exposes the mathematical hypothesis such a premise stands for. The example
supplies no proof of LWE hardness or numerical security estimate.

## The Regev scheme

[Parameters.lean](RegevPKE/Parameters.lean) sets the dimension, the coefficient width,
the modulus and the row count as functions of `κ`; the extra rows supply entropy for the
leftover hash lemma. The [algebra](RegevPKE/Scheme.lean) of one-bit Regev encryption works
with the expanded key: KeyGen names a random matrix by a seed queried in the random oracle
and publishes the seed with a noisy product; Enc returns a random binary combination of the
rows with the message in the high bit; Dec reads that bit. [Noise](RegevPKE/Noise.lean)
samples centered binomial errors, [Leftover](RegevPKE/Leftover.lean) proves statistical
hiding with a uniform public key, and [Registry](RegevPKE/Registry.lean) identifies the
exact distributions and wire format of the LWE game. The [implementation graph](Regev/Graph.lean)
uses these parameters. The [submission](Regev/Submission.lean) proves correctness and
derives IND-CPA from the decision premise using the [reduction](Regev/Reduction.lean).

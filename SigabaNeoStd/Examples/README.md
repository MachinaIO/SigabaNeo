# One-bit public-key encryption in five DSL declarations

The [primitive](PKE.lean) describes the interface and games. The [problem](PKEBit.lean)
fixes the security target and names the allowed assumption and oracle. The
[submission](RegevPKE/Submission.lean) fills the holes and proves its own target.
The other two declarations, [decision LWE](../Lattices/LWE.lean) and the
[random oracle](../Foundations/RandomOracle.lean), are reusable library definitions.

Build with `lake build SigabaNeoStd.Examples.RegevPKE.Submission`. To inspect the
declarations, put this block in `Example.lean` and run `lake env lean Example.lean`.

```lean
import SigabaNeoStd.Examples.RegevPKE.Submission

open SigabaNeo SigabaNeo.Examples SigabaNeo.Examples.RegevPKE

#sigaba_show PublicKeyEncryption
#sigaba_show Lattices.LWE.Game
#sigaba_show Foundations.RandomOracle
#sigaba_show BitPKE
#sigaba_show Regev

example : Submission.Goal problem BitPKE.assumptions Regev.data := Regev
example : DSL.Spec Regev.data := Regev.1
example : Regev.data.Valid (Registry.initial BitPKE.assumptions) := Regev.2
example : oracle.Holds ROM.shared := ROM.shared_holds

#check premise_iff
#check correctness
#check CPA.realizes
#print axioms SigabaNeo.Examples.RegevPKE.Regev
```

The CLI can check the closed theorem in the same sandbox as other submissions.
Run this command from a built checkout with the verifier prerequisites installed.

```sh
python3 python/sigaba_research.py statement submission \
  --import SigabaNeoStd.Examples.RegevPKE.Submission \
  --theorem SigabaNeo.Examples.RegevPKE.Regev --check
```

Omit `--check` to print the Lean target and a type check of the proof.

## What each declaration specifies

| Declaration | Choice |
| --- | --- |
| [`PublicKeyEncryption`](PKE.lean) | Types for keys, messages and ciphertexts, the three algorithms, a decryption error game and a single adaptive left-or-right challenge. The primitive is independent of all oracles and assumptions. |
| [`BitPKE`](PKEBit.lean) | Messages are Booleans. The error bound is zero at every index. The IND-CPA target is `growth(2 ^ κ)`. The problem lists the allowed assumptions and oracles. |
| [`LWE.Game`](../Lattices/LWE.lean) | The game at a concrete parameter. `BitPKE` applies it to [`parameters κ`](RegevPKE/Parameters.lean). `decision_eq` identifies the resulting family with `LWE.decision`. |
| [`RandomOracle`](../Foundations/RandomOracle.lean) | Public `Hash` and private `Program` share a table. [`holds_lazySampling`](../Foundations/RandomOracle/Implementation.lean) exhibits a family satisfying both properties for every output length. |
| [`Regev`](RegevPKE/Submission.lean) | Concrete wire types, machines, costs, a choice of oracle, and proofs. Only IND-CPA uses the LWE premise. |

The five declarations have no external arguments. `LWE.Game` declares a slot
`p : Params`, and `RandomOracle` declares `ℓ : ℕ → ℕ`. In the problem, `DLWE`
sets `p := parameters κ` and `RO` sets `ℓ := matrixBits`. Both are required.
No parameters remain to be supplied to `Regev` at verification time.

Read a `?` in the problem as a slot for the submission to fill. For example,
`PK SK CT := ?` leaves the three wire types open, and the submission chooses
`Bits` for all three. The problem names the oracle `RO` and the decision assumption
`DLWE`. The submission chooses `oracles := [RO]`, so its machines can query `Hash`.
The primitive's `KeyGen`, `Enc` and `Dec` signatures stay unchanged.

**What is assumed?** The problem assigns the LWE family the initial rate
`growth(2 ^ (32 * κ))`. The submission requests that rate with `INDCPA assumes DLWE`.
`Regev.2` checks that the initial registry covers this request. `premise_iff` exposes
the mathematical hypothesis used by the proof. The example supplies no proof of LWE
hardness or numerical security estimate. If the registry changes, the original request
remains in `Regev.data.deps` for a fresh eligibility check.

## Where the random matrix comes from

[Parameters.lean](RegevPKE/Parameters.lean) sets the dimension `n = (κ + 1)³`,
the coefficient width `K = 20 + 6 · Nat.size (κ + 1)`, the modulus `q = 2ᴷ`
and the row count `m = (n + 1) · K + κ + 8`. All arithmetic below is modulo `q`.

1. **KeyGen** draws a uniform κ-bit seed ρ, asks `Hash ρ` for `m · n · K` bits
   and reads them as a matrix A. It samples a uniform secret s and independent
   centered binomial errors e with parameter κ + 1. The public key is
   (ρ, b) with b = As + e. The secret key is s.
2. **Enc** recovers A by querying the same table at ρ. For a fresh uniform
   binary vector r of length m it returns (u, v) = (Aᵀr, bᵀr + μ · q/2).
3. **Dec** reads the high bit of v − sᵀu + q/4. The residual error is eᵀr.
   The bound `noise_margin` keeps every supported error inside the decoding
   interval, including at κ = 0.

The [algebra](RegevPKE/Scheme.lean) is connected to [tape machine runs](RegevPKE/Machines.lean)
by `run_key`, `run_enc` and `run_dec`. [Correctness](RegevPKE/Correct.lean) covers
the complete DSL run, including output decoding faults. The proof uses the
[shared oracle history](RegevPKE/Oracle.lean) for every implementation satisfying
the oracle properties. The witness `ROM.shared` is one such implementation.

## Following the IND-CPA proof

1. [Games](RegevPKE/Games.lean) unfolds the two requirements by definitional
   equality. [Bridge](RegevPKE/Bridge.lean) relates the real game to an
   [interactive experiment](RegevPKE/Interaction.lean). The adversary can ask
   for the key and make public hash queries before and after the challenge.
   A malformed pair leaves the challenge available. Only the first valid pair
   receives a ciphertext.
2. [Registry](RegevPKE/Registry.lean) identifies the exact encoded distributions.
   For each challenge bit the [simulator](RegevPKE/Simulator.lean) reads the
   instance (A, b), samples ρ and answers `Hash ρ` with A. It maintains a lazy
   table for other inputs. `CPA.realizes` proves equality of output distributions
   for each instance when the adversary's machine cost is at most 2^κ.
3. On the uniform side, [the leftover hash bound](RegevPKE/Leftover.lean)
   includes the entire expanded public key. [Adaptive](RegevPKE/Adaptive.lean)
   moves the unshifted mask draw before the interaction and proves that
   shifting a uniform mask hides the selected bit.
4. [Overhead](RegevPKE/Overhead.lean) proves that the simulator eventually
   costs at most `(2^κ)^29` times the adversary's machine cost. Adversaries
   above the `2^κ` budget already meet the target since squared advantage
   is at most one.
   [Reduction](RegevPKE/Reduction.lean) combines the two computational and
   two statistical gaps. For each ε > 0 and all sufficiently large κ, every
   admissible adversary pays at least `2^((1 − ε) · κ) · Adv²`, with oracle
   queries charged.

## Why the three costs differ

[Cost](RegevPKE/Cost.lean) certifies matching upper and lower growth rates for the
compiled machines. The [upper bounds](RegevPKE/MachineBounds.lean) count sweeps
and tape lengths. The [lower bounds](RegevPKE/ExecutionBounds.lean) exhibit actual
execution paths on framed inputs. Both oracle calls use a reply of exactly
`matrixBits κ` bits. The witnesses do not rely on a timeout while loading a long
malformed input.

| Algorithm | Tight degree | Work on the exhibited path |
| --- | --- | --- |
| KeyGen | 12 | Writing the unary cap for the matrix reply adds one bit per sweep. The reply length has degree 6. |
| Enc | 15 | The multiplication reads columns by skipping intervening entries. A tape holding the matrix stays occupied throughout these sweeps. |
| Dec | 6 | Reading the secret-key field appends one bit at a time. The field length has degree 3. |

The charged cost is the transition table length plus the maximum, on one run, of
executed steps and query charges together. Runs stop at halt or timeout. For degree `d`
the cost lies between `κ^(d − ε)` and `κ^(d + ε)` eventually for every `ε > 0`.
This convention absorbs logarithmic factors. These are costs of the particular tape
programs in this example. They imply no optimality result for public-key encryption.

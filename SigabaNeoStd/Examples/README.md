# A complete DSL example with one-bit public-key encryption

Start with [the primitive](PKE.lean), [the problem](PKEBit.lean) and
[the submission](RegevPKE/Submission.lean). These three short files separate
the interface, the security target and the implementation. [Solution.lean](RegevPKE/Solution.lean)
puts the pieces together.

From the project root, build the example with
`lake build SigabaNeoStd.Examples.RegevPKE.Solution`. Paste the following into a
file named `Example.lean` and run `lake env lean Example.lean` to inspect the five DSL declarations
and check the result types.

```lean
import SigabaNeoStd.Examples.RegevPKE.Solution

open SigabaNeo SigabaNeo.Examples SigabaNeo.Examples.RegevPKE

#sigaba_show PublicKeyEncryption
#sigaba_show BitPKE
#sigaba_show DecisionLWE
#sigaba_show Foundations.RandomOracle
#sigaba_show Regev

example : Regev.Valid (Registry.initial BitPKE.assumptions) := submission_valid
example : DSL.Spec Regev := solution
example : oracle.Holds ROM.shared := ROM.shared_holds

#check premise_iff
#check correctness
#check CPA.realizes
#print axioms SigabaNeo.Examples.RegevPKE.solution
```

## What each declaration specifies

| Declaration | Choice |
| --- | --- |
| [`PublicKeyEncryption`](PKE.lean) | Types for keys, messages and ciphertexts, the three algorithms, a decryption error game and a single adaptive left-or-right challenge. The primitive is independent of all oracles and assumptions. |
| [`BitPKE`](PKEBit.lean) | Messages are Booleans. The error bound is zero at every index. The IND-CPA target is `growth(2 ^ κ)`. The problem lists the allowed assumptions and oracles. |
| [`DecisionLWE`](RegevPKE/Parameters.lean) | A growing family of decision problems. The equality `decision_eq` identifies the registration with the existing [`LWE.decision`](../Lattices/LWE.lean). |
| [`RandomOracle`](../Foundations/RandomOracle.lean) | Public `Hash` and private `Program` share a table. [`holds_lazySampling`](../Foundations/RandomOracle/Implementation.lean) exhibits a family satisfying both properties for every output length. |
| [`Regev`](RegevPKE/Submission.lean) | Concrete wire types, machines, costs and the oracle instance. Only IND-CPA uses the LWE premise. |

Read a `?` in the problem as a slot for the submission to fill. For example,
`PK SK CT := ?` leaves the three wire types open, and the submission chooses
`Bits` for all three. The line `oracles := ? ⊆ [RandomOracle matrixBits]` allows
a subset of the list. Regev selects that oracle, so its machines can query
`Hash`. The primitive's `KeyGen`, `Enc` and `Dec` signatures stay unchanged.

**What is assumed?** The example assigns the registered LWE family the rate
`growth(2 ^ (32 * κ))`. This is a hypothesis chosen for the reduction.
`submission_valid` proves that the initial registry covers the requested rate.
`premise_iff` exposes the separate mathematical hardness statement. The example
neither proves that hypothesis nor estimates the security of concrete parameters.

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

Finally, [Cost](RegevPKE/Cost.lean) proves matching upper and lower bounds on the
declared machine costs, including clocks, description lengths and queries.
The degrees are 54 for KeyGen and Enc and 27 for Dec. In the DSL a tight degree d
places the cost between `κ^(d − ε)` and `κ^(d + ε)` eventually for every ε > 0.
This convention absorbs logarithmic factors. These degrees describe the compiled
tape machines and their clocks.

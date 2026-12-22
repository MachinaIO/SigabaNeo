# Sigaba Neo

Sigaba Neo is an AI harness that carries out cryptographic research end to end and
autonomously, from cryptanalysis to optimization ([concept](https://hackmd.io/@MachinaIO/HJVC8FqRze)).

- A **problem author** defines a cryptographic primitive in Lean: its parameters, algorithms,
  propositions (correctness, security, or anything else) and cost function.
- A **Design AI** implements the algorithms as Turing machines and chooses parameters. It proves in
  Lean that the implementation satisfies every proposition, and bounds its cost. It may introduce
  new hardness assumptions, registering each with the strength it claims.
- A **Cryptanalysis AI** finds attacks against assumptions whose claimed strength is too high,
  proves them in Lean, and so cuts that strength back.

Two principles hold throughout:

- **The harness trusts no AI.** Every final output is a theorem that Lean checks.
- **The harness has no notion of correctness or security of its own.** It checks only that the
  author's propositions hold.

Strength is lowered only by proven attacks, and only ever goes down.

```mermaid
flowchart LR
  A[Problem author] -- primitive in Lean --> H[Verification layer]
  H -- primitive, registered assumptions --> D[Design AI]
  D -- submission, new assumptions --> H
  H -- assumptions and their strength --> C[Cryptanalysis AI]
  C -- proven attacks --> H
  H -- verified results --> A
```

This repository provides the Lean 4 verification layer (`SigabaNeo`, `SigabaNeoDSL`,
`SigabaNeoStd`, and the standalone `sigaba` CLI) for ordinary Lake projects. Search,
orchestration, and workflow management are left to your external AI harness.

## Example: what humans review

Lean checks that every proof matches its statement, not that the statement says what you
intended. **Humans only need to review the short DSL specifications below** — the
primitive, assumptions, oracles, problem, and the claimed types/costs/premises of a
submission.

**Everything else does not need to be read manually.** Turing-machine implementations,
encodings, simulators, reduction algebra, and proof scripts can be thousands of lines of
AI-generated Lean; `sigaba verify` recompiles them from source in isolation, replays the
modules in the Lean kernel, forbids `sorry` and non-standard axioms, and guarantees that
the submission theorem proves the exact specification.

The [one-bit Regev PKE example](SigabaNeoStd/Examples/README.md) consists of five
declarations:

### 1. Primitive ([`PKE.lean`](SigabaNeoStd/Examples/PKE.lean))

Defines the interface, games, and security/correctness requirements — independent of any
assumption or oracle.

```lean
sigaba primitive PublicKeyEncryption where
  types
    PK SK Msg CT
  given (unary κ)

  algorithms
    KeyGen ()                 → (pk : PK, sk : SK) randomized
    Enc    (pk : PK, μ : Msg) → (ct : CT) randomized
    Dec    (sk : SK, ct : CT) → (μ : Msg)

  game DecryptionError :=
    (μ : Msg) ← receive
    (pk, sk) ← KeyGen
    ct ← Enc pk μ
    ν ← Dec sk ct
    return ν ≠ μ

  game LeftRight (b : Bool) :=
    (pk, _) ← KeyGen
    oracle PublicKey (x : Bits) := pk
    oracle Challenge (x : Msg, y : Msg) once := Enc pk (if b then y else x)

  requirement Correct (δ : ℝ) := Pr[DecryptionError] ≤ δ
  requirement INDCPA  (t : Growth) := DecisionHard LeftRight at t
```

### 2. Assumption ([`ModuleLWE.lean`](SigabaNeoStd/Lattices/ModuleLWE.lean), [`LWE.lean`](SigabaNeoStd/Lattices/LWE.lean))

Defines a hardness game (here Decision Module-LWE, specialized by `LWE.Game` at ring
degree 1).

```lean
sigaba assumption Game where
  slots
    p : Params
  decision (real : Bool) :=
    s ← secretLaw p
    A ← $ Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q)
    e ← errorLaw p
    u ← $ (Fin p.m → Fin p.N → ZMod p.q)
    send (Cslib.Crypto.ModuleLWE.encodeSample
      (A, if real then Cslib.Crypto.ModuleLWE.sample A s e else u))
```

### 3. Oracle ([`RandomOracle.lean`](SigabaNeoStd/Foundations/RandomOracle.lean))

Defines idealized operations, query prices, and the properties every oracle
implementation must satisfy.

```lean
sigaba oracle RandomOracle where
  slots
    ℓ : ℕ → ℕ

  public algorithms
    Hash    (x : α) → (h : BitVec (ℓ κ))
  private algorithms
    Program (x : α, h : BitVec (ℓ κ)) → (ok : Bool)

  cost
    Hash    := κ + |x|
    Program := κ + |x|

  game Lazy (isReal : Bool) :=
    var T : Bits ⇀ BitVec (ℓ κ) := ∅
    oracle H (x : Bits) :=
      if isReal then Hash x
      else match T x with
        | some h => h
        | none => h ← $ BitVec (ℓ κ); T x := h; h

  game LazyProgrammable (isReal : Bool) :=
    var T : Bits ⇀ BitVec (ℓ κ) := ∅
    oracle H (x : Bits) :=
      if isReal then Hash x
      else match T x with
        | some h => h
        | none => h ← $ BitVec (ℓ κ); T x := h; h
    oracle P (x : Bits, h : BitVec (ℓ κ)) :=
      if isReal then Program x h
      else if (T x).isSome then false
      else T x := h; true

  property Random       := Adv[Lazy] = 0
  property Programmable := Adv[LazyProgrammable] = 0
```

### 4. Problem ([`PKEBit.lean`](SigabaNeoStd/Examples/PKEBit.lean))

Fixes the target message type, security/correctness bounds, allowed assumptions with
initial strengths, and allowed oracles. `?` marks slots left open for the submission.
This is what you freeze with `sigaba statement snapshot`.

```lean
sigaba problem BitPKE : PublicKeyEncryption where
  Msg := Bool
  PK SK CT := ?
  implementation := ?
  Correct.δ := 0
  INDCPA.t := growth(2 ^ κ)
  cost KeyGen Enc Dec := ?
  assumptions
    DLWE := Lattices.LWE.Game
      p := parameters κ
      strength growth(2 ^ (32 * κ))
  oracles
    RO := RandomOracle
      ℓ := matrixBits
```

### 5. Submission ([`Submission.lean`](SigabaNeoStd/Examples/RegevPKE/Submission.lean))

Fills the open slots, declares claimed costs and assumed premises, and attaches the
proofs. You only need to check the top-level claims (types, costs, oracles, `assumes`);
the `proof` block and all imported implementation and proof files are verified by Lean.

```lean
sigaba submission Regev : BitPKE where
  PK SK CT := Bits
  implementation := impl
  cost
    KeyGen := growth(κ ^ 12)
    Enc    := growth(κ ^ 15)
    Dec    := growth(κ ^ 6)
  oracles := [RO]
  Correct assumes nothing
  INDCPA assumes DLWE
  proof
    Correct := by
      intro _ I hI
      exact (correct_iff I).mpr (correctness hI)
    INDCPA := by
      intro premises I hI
      have hp : premise.Holds := premises premise (List.mem_singleton_self _)
      exact (indcpa_iff I).mpr (CPA.secure Overhead.efficient hp hI)
    cost KeyGen := tight_key
    cost Enc := tight_enc
    cost Dec := tight_dec
```

## Quick start

Requires Linux with Python 3.10+, Git, Elan, and Bubblewrap (`bwrap`).

```sh
CORE=$(pwd -P)
elan toolchain install "$(cat lean-toolchain)"
lake build
export PATH="$CORE/bin:$PATH"
sigaba doctor --json
```

Try the standalone example project:

```sh
work=$(mktemp -d)
python3 "$CORE/tests/prepare_example.py" "$work/ExampleProject"
cd "$work/ExampleProject"
lake build
sigaba verify --project . --module ExampleProject.Result \
  --theorem ExampleProject.result --json
```

To verify against a fixed, reviewed problem specification:

```sh
sigaba statement snapshot --project . --module ExampleProject.Spec \
  --problem ExampleProject.Fixed --out "$work/problem.json" --json

sigaba verify --project . --module ExampleProject.Result \
  --theorem ExampleProject.result --against "$work/problem.json" --json
```

Exit codes: `0` verified, `1` rejected, `2` environment or configuration error.

## Using with your own project

Add `SigabaNeo` as a Lake dependency (pinned to the same Git revision or local path as your
Core checkout), align `lean-toolchain`, and import `SigabaNeoDSL` or `SigabaNeoStd` modules.
See [Verification guide](docs/VERIFICATION.md) for setup, Docker usage, and limits, or
[Migration](docs/MIGRATION.md) if upgrading from the earlier DAG workflow.

An optional documentation skill is available at [plugin/skills/sigaba/SKILL.md](plugin/skills/sigaba/SKILL.md)
(see [plugin/README.md](plugin/README.md) for Claude Code, Codex, and Antigravity installation).

## Documentation

| Topic | Where to look |
| --- | --- |
| Concept | [Sigaba Neo concept](https://hackmd.io/@MachinaIO/HJVC8FqRze) |
| DSL and problem authoring | [DSL reference](docs/DSL.md), [problem authoring](plugin/skills/sigaba/references/problem-authoring.md) |
| Primitives, assumptions & costs | [Primitives](docs/PRIMITIVES.md), [Assumptions](docs/ASSUMPTIONS.md), [Asymptotics](docs/ASYMPTOTIC.md), [Standings](SigabaNeo/Standings.lean) |
| Standard library & examples | [SigabaNeoStd](SigabaNeoStd.lean), [one-bit PKE](SigabaNeoStd/Examples/README.md), [OTP](SigabaNeoStd/Foundations/OTP.lean), [PolyUHF](SigabaNeoStd/Foundations/PolyUHF.lean), [predicate encryption](AdvancedEncryption/README.md) |
| Verification & trust boundary | [Verification guide](docs/VERIFICATION.md), [Design](docs/DESIGN.md), [pinned dependencies](docs/M0.md), [benchmarks](docs/LEARNING.md) |

## Tests

```sh
cd "$CORE"
./tests/run.sh -j 4 --inner 1 test_consumer test_project test_migration test_distribution
./tests/run.sh
```

See [acceptance record](docs/ACCEPTANCE.md) for full verification results.

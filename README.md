# Sigaba Neo

Sigaba Neo is an AI harness that carries out cryptographic research end to end and
autonomously, from cryptanalysis to optimization ([concept](https://hackmd.io/@MachinaIO/HJVC8FqRze)).

- A **problem author** defines a cryptographic primitive in Lean: its parameters, algorithms,
  propositions (correctness, security, or anything else).
- A **Design AI** implements the algorithms with NAND circuits and chooses
  parameters. It proves every proposition and the exact NAND cost formulas for the circuit in Lean.
  It may introduce new hardness assumptions, registering each with the strength it claims.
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
`SigabaNeoStd`, `SigabaNeoLatex`, and the standalone `sigaba` CLI) for ordinary Lake projects. Search,
orchestration, and workflow management are left to your external AI harness.
The [NanoClimb adapter](experiments/nanoclimb/README.md) ranks submissions by
[certified NAND cost functions](docs/CIRCUIT.md#certified-comparison-of-cost-functions).
Changes at finitely many indices cannot earn a better score. The caller chooses the
problem and which certified algorithms to compare in priority order.

## Library layout

Start with [SigabaNeoStd.lean](SigabaNeoStd.lean) or import just the module you need.

| Area | Contents |
| --- | --- |
| [Primitives](SigabaNeoStd/Primitives.lean) | One `sigaba primitive` declaration per file |
| [Oracles](SigabaNeoStd/Oracles.lean) | Oracle definitions and separate implementations |
| [Crypto](SigabaNeoStd/Crypto.lean) | Shared parameters, constructions and proofs |
| [Probability](SigabaNeoStd/Probability/) | Products of discrete laws, finite enumerations and fair-coin tapes |
| [Lattices](SigabaNeoStd/Lattices.lean) | Lattice algorithms and [Regev PKE](SigabaNeoStd/Lattices/PKE/README.md) |
| [Codes](SigabaNeoStd/Codes.lean) | Code-based assumptions such as [decision LPN](SigabaNeoStd/Codes/LPN.lean) |
| [Circuit](SigabaNeoStd/Circuit.lean) | Reusable operations, circuit composition, proofs and reports |
| [SigabaNeoLatex](SigabaNeoLatex.lean) | TeX and MathML for the [checked formula language](SigabaNeo/Trusted/Paper.lean) |
| [Machines](SigabaNeoStd/Machines.lean) and [Encode](SigabaNeoStd/Encode/) | Tape programs and data encodings |

[Trusted](SigabaNeo/Trusted/) defines the Component contract, circuit semantics, costs and acceptance
rules. Std and individual projects supply implementations and proofs that the verifier checks.
[AdvancedCryptography](AdvancedCryptography/README.md) is a separate Lake project for
[ideal obfuscation and strong XiO](AdvancedCryptography/README.md#obfuscation) and the
[ExpLUT predicate-encryption implementation](AdvancedCryptography/PE/ExpLUT.lean).

Run `python3 -B python/check_layout.py` before building. This checks the Core libraries
and AdvancedCryptography for misplaced declarations and forbidden import paths. CI and
`./tests/run.sh` run the same [source check](python/check_layout.py). For another project
pass `--project path/to/source-root` from the Core checkout. Lean checks the declaration
names again during elaboration. Use `sigaba verify` for the independent proof verdict.

## What humans review

Review the primitive, assumptions, oracles, problem, and each submission's types, oracles
and premises. The [circuit report](docs/CIRCUIT.md) shows the implementation, costs and the
source of new or changed Component meanings. For a [mathematical presentation](docs/PAPER.md)
also review the notation, parameter definitions, input domain, sampling laws, bindings
and output encoding. These choices determine what the formulas mean.

`sigaba verify` recompiles the submission in isolation, replays the modules in the Lean
kernel, checks axiom use and binds the submission theorem to the selected specification.
The verifier also extracts the ordered formulas from the replayed submission data.

The [one-bit Regev implementation](SigabaNeoStd/Lattices/PKE/README.md) uses five
declarations.

Each `sigaba` declaration uses the exact, case-sensitive name of its `.lean` file, without the
extension. Put the declaration in the top file and its helpers in the directory below it.
For example, [`Regev.lean`](SigabaNeoStd/Lattices/PKE/Regev.lean) declares `sigaba submission Regev`.

### 1. Primitive ([`PublicKeyEncryption.lean`](SigabaNeoStd/Primitives/PublicKeyEncryption.lean))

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
  requirement INDCPA  (t : Size .bound) := DecisionHard LeftRight at t
```

### 2. Assumption ([`ModuleLWE.lean`](SigabaNeoStd/Lattices/ModuleLWE.lean), [`LWE.lean`](SigabaNeoStd/Lattices/LWE.lean))

Defines a hardness game (here Decision Module-LWE, specialized by `LWE` at ring
degree 1).

```lean
sigaba assumption ModuleLWE where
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

### 3. Oracle ([`RandomOracle.lean`](SigabaNeoStd/Oracles/RandomOracle.lean))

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

### 4. Problem ([`BitPKE.lean`](SigabaNeoStd/Lattices/PKE/BitPKE.lean))

The problem fixes the message type, correctness and security targets, allowed assumptions
and oracles. Regev chooses the LWE regime and states its required rate in the submission.
A question mark leaves a slot open. Every problem leaves `implementation := ?` open.
This is what you freeze with `sigaba statement snapshot`.

```lean
sigaba problem BitPKE : PublicKeyEncryption where
  Msg := Bool
  PK SK CT := ?
  implementation := ?
  Correct.δ := 0
  INDCPA.t := growth(2 ^ κ)
  assumptions
    Lattices.LWE
  oracles
    RO := RandomOracle
      ℓ := matrixBits
```

### 5. Submission

The [Regev submission](SigabaNeoStd/Lattices/PKE/Regev.lean) fills the wire types
and selects the [circuit](SigabaNeoStd/Lattices/PKE/Regev/Circuit.lean) for `KeyGen`, `Enc` and `Dec`.
The first two algorithms expand a seed into a public matrix using the shared random oracle.
Only IND-CPA requires the problem's decision LWE premise.

```lean
sigaba submission Regev : BitPKE where
  PK SK CT := Bits
  implementation := regev
  circuits := SigabaNeo.Circuit.Direct.Compiler.standard
  costs
    let ℓ := Size.clog2 (κ + 2)
    let d := (κ + 1) ^ 3
    let w := 20 + 6 * ℓ
    let m := (d + 1) * w + κ + 8
    let add := 5 + (19 + 6 * ℓ) * 9
    let dot := d * (w * (w * 2 + add) + add)
    let bitDot := m * (w * 2 + add)
    KeyGen := m * ((κ + 1) * add + (κ + 1) * add + 10 * w) + m * (dot + add)
    Enc := d * bitDot + (bitDot + add)
    Dec := dot + 10 * w + add
  paper := Regev.Paper.book
  oracles := [RO]
  Correct assumes nothing
  INDCPA assumes LWE (regime := Regime.regime) with growth(2 ^ (32 * κ))
  proof
    costs
      KeyGen := by regev_cost keyGen_work
      Enc := by regev_cost enc_work
      Dec := by regev_cost dec_work
    realized := SigabaNeo.Circuit.Direct.Compiler.standard_correct regev Regev.supported Regev.wired
    Correct := correct _ rfl rfl
    INDCPA := fun h hd I hI => indcpa keyGenSpec encSpec efficient _ (fun _ _ => rfl) hd I hI
```

Every registry submission proves that its [submitted NAND circuits](docs/CIRCUIT.md)
match the source program for every input, random draw and external reply. This includes
auxiliary algorithms. The same circuits determine the exact score.
Every `sigaba submission` gives one formula per algorithm in `costs`.
The `costs` block inside `proof` supplies a proof for each name.
The DSL generates `U.costs`, which certifies all algorithms for every sufficiently large κ.
The `let` bindings above share intermediate expressions across algorithms. In particular,
`ℓ` is ⌈log₂(κ + 2)⌉, `d` is the dimension, `w` is the bit width and `m` is the row count.
See the [Regev schedule proofs](SigabaNeoStd/Lattices/PKE/Regev/NandCosts.lean)
and the [five ExpLUT algorithms](AdvancedCryptography/README.md#certified-nand-counts).

```sh
bin/sigaba circuit cost --module SigabaNeoStd.Lattices.PKE.Regev \
  --submission SigabaNeo.Lattices.PKE.Regev --json > regev-cost.json
bin/sigaba circuit score regev-cost.json --order Enc,Dec,KeyGen
```

The [fixed interface](docs/FIXED.md) uses the same scoring unit. The source
program also determines the work, latency and Component sum used in analysis.
Use [`--steps`](docs/CIRCUIT.md#exact-work-functions) for its exact machine step functions.
The [Regev construction](SigabaNeoStd/Lattices/PKE/Regev/Paper.lean) presents these algorithms
as parameter equations, draws and calculations. Lean checks the parameter equations and
the joint output law, including the oracle state. `sigaba circuit report` produces standard LaTeX,
a web page and a review diff. `sigaba circuit check-tex` compares a saved document with a
fresh generation. See [Writing and checking a construction](docs/PAPER.md).
For a small circuit, see the [schoolbook versus NTT polynomial product](SigabaNeoStd/Circuit/Examples/PolyMul.lean).

## Quick start

Requires Linux with Python 3.10+, Git, Elan, and Bubblewrap (`bwrap`).

```sh
CORE=$(pwd -P)
elan toolchain install "$(cat lean-toolchain)"
lake build
export PATH="$CORE/bin:$PATH"
sigaba doctor --json
```

### Check the circuit submissions

Run these commands from the repository root. The first checks Regev against `BitPKE`.
The second checks [ExpLUT](AdvancedCryptography/README.md) against `GrowingBranchingPE`.

```sh
./bin/sigaba verify --module SigabaNeoStd.Lattices.PKE.Regev --theorem SigabaNeo.Lattices.PKE.Regev --json
./bin/sigaba verify --project AdvancedCryptography --module PE.ExpLUT --theorem AdvancedCryptography.ExpLUT --jobs 4 --timeout 21600 --json
```

These checks use each submission's declared problem. The verifier replays Regev from
the built standard library and rebuilds the local ExpLUT modules in isolation before
replay. For an external project, use `--against` to require a reviewed problem reference.
CI builds the [ledger](docs/ASSUMPTIONS.md) with `lake -d AssumptionLedger build` and
adds `--ledger` to both checks. The security claims are asymptotic and conditional on
the stated hardness premises.

To inspect the circuit, metrics, oracles and premises of that exact declaration after building it,
run the [submission report](docs/CIRCUIT.md#reports-pages-and-diffs).

```sh
./bin/sigaba circuit report --project AdvancedCryptography --module PE.ExpLUT \
  --submission AdvancedCryptography.ExpLUT --out out/explut
```

### Try a standalone project

```sh
work=$(mktemp -d)
python3 "$CORE/tests/prepare_example.py" "$work/ExampleProject"
cd "$work/ExampleProject"
lake build
sigaba verify --project . --module ExampleProject.EchoIdentity \
  --theorem ExampleProject.EchoIdentity --json
```

To verify against a fixed, reviewed problem specification:

```sh
sigaba statement snapshot --project . --module ExampleProject.Fixed \
  --problem ExampleProject.Fixed --out "$work/problem.json" --json

sigaba verify --project . --module ExampleProject.EchoIdentity \
  --theorem ExampleProject.EchoIdentity --against "$work/problem.json" --json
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
| Implementation circuits, programs, cost & Component diffs | [Circuits](docs/CIRCUIT.md), [schoolbook vs NTT](SigabaNeoStd/Circuit/Examples/PolyMul.lean), `sigaba circuit report` |
| NAND circuits, subcircuits and machine games | [Fixed circuits](docs/FIXED.md) |
| CUDA implementations of lattice subcircuits and PTX replay | [GPU verification](docs/GPU.md) |
| Mathematical presentations | [Author and check a paper](docs/PAPER.md), [SigabaNeoLatex](SigabaNeoLatex.lean), [checked formula language](SigabaNeo/Trusted/Paper.lean) |
| Standard library & implementations | [SigabaNeoStd](SigabaNeoStd.lean), [Regev one-bit PKE](SigabaNeoStd/Lattices/PKE/Regev.lean), [ExpLUT predicate encryption](AdvancedCryptography/README.md) |
| Verification & trust boundary | [Verification guide](docs/VERIFICATION.md), [Design](docs/DESIGN.md), [pinned dependencies](docs/M0.md), [benchmarks](docs/LEARNING.md) |

## Tests

Every test run requires the [ExpLUT GPU certificate](docs/GPU.md#certifying-a-submission)
for the full submitted family. A missing proof source or a failed audit
causes the suite to fail. The suite also checks the [runtime PTX execution
and distribution proofs](docs/GPU.md#execution-proofs-for-the-runtime-entries).
The [runtime checks](docs/GPU.md#running-the-explut-component-tests)
can also send the same Lean component calls to a CUDA device.

```sh
cd "$CORE"
./tests/run.sh -j 4 --inner 1 test_consumer test_project test_migration test_distribution
./tests/run.sh
```

See [acceptance record](docs/ACCEPTANCE.md) for full verification results.

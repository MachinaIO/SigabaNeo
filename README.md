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

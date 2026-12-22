# SigabaNeo

SigabaNeo is a Lean 4 library and an independent verifier for cryptographic submissions.
Define a problem, import reusable results, and prove a named submission in an ordinary
Lake project. Your project owns the source, notes and history. A person, CI job or external
harness can call the same command and use the JSON result. All choices about research,
coordination and publication stay with the caller.

| Operation | Result |
| --- | --- |
| `lake build` | A development build of the package |
| `sigaba verify` | An independent check of one closed theorem for its own goal |
| `sigaba verify --against FILE` | The same proof check plus a match to a separately reviewed problem |
| `SigabaNeo.rankSubmissions` in Lean | Eligibility and cost order for supplied entries and a given strength schedule |

## Try a standalone project

Start at the root of a **trusted Core checkout** with CLI 0.9.0. Use Linux with Python
3.10+, Git, Elan, and Bubblewrap with user namespaces. The toolchain is pinned to
`leanprover/lean4:v4.36.0-rc2`. Provisioning may use the network. Verification runs
offline. Never run ordinary build commands on untrusted source.

```sh
CORE=$(pwd -P)
elan toolchain install "$(cat lean-toolchain)"
lake build
export PATH="$CORE/bin:$PATH"
sigaba doctor --json

work=$(mktemp -d)
python3 "$CORE/tests/prepare_example.py" "$work/ExampleProject"
cd "$work/ExampleProject"
lake build
sigaba verify --project . --module ExampleProject.Result \
  --theorem ExampleProject.result --json
```

The [example](tests/integration/ExampleProject) is a separate Lake package with a path
dependency on this checkout. The setup helper reuses provisioned pins. Its two named
[lemmas](tests/integration/ExampleProject/ExampleProject/Lemmas.lean) contribute to the
[submission](tests/integration/ExampleProject/ExampleProject/Result.lean).
The teaching primitive has two trivial requirements and a real cost obligation. It
does not establish that the machine returns its input.

The first verdict has `scope = submission` and `approvedProblemMatched = null`. For a
fixed problem, start with a clean copy from the problem author. The untouched example
serves that purpose here.

```sh
sigaba statement snapshot --project . --module ExampleProject.Spec \
  --problem ExampleProject.Fixed --out "$work/problem.json" --json
```

Review the [problem](tests/integration/ExampleProject/ExampleProject/Spec.lean),
parameters, registry, imported sources and allowed choices. If approved, keep the
snapshot and its `approvalDigest` outside the submitter's control. Proofs outside those
modules can change. In the candidate project, run the following command.

```sh
sigaba verify --project . --module ExampleProject.Result \
  --theorem ExampleProject.result --against "$work/problem.json" --json
```

Require exit 0, `verdict = verified`, `scope = approved_problem`, the expected digest and
`approvedProblemMatched = true`. Exit 1 rejects a candidate. Exit 2 means no proof verdict
was obtained. Inspect `phase` and `diagnostic`. The verifier builds fresh inputs, checks
ownership and the exact target, replays the relevant modules and checks the proof's
axioms. Its verdict covers this theorem in the reported environment.

## Use your existing project

Add `SigabaNeo` as a Lake dependency at the same full published Git revision as your
Core checkout, or select the checkout by path for local changes. Align `lean-toolchain`,
resolve and review `lake-manifest.json`, then import `SigabaNeoDSL` or individual library
modules. Install the CLI separately by putting this checkout's `bin` on `PATH`.
See [installation, both scopes and Docker](docs/VERIFICATION.md) for the supported
layouts, offline prerequisites and limits. For the previous workflow see
[Migration](docs/MIGRATION.md).

No plugin, AI client, GitHub login, service or project registration is needed.
The optional [sigaba-neo plugin](plugin/README.md) distributes a single
[Markdown skill](plugin/skills/sigaba/SKILL.md). Open it directly or copy
`plugin/skills/sigaba/` with its five references to a skill directory. For an optional
client install, use the [local installation commands](plugin/README.md#optional-local-plugin-installation).
Use the plugin and Core from the same 0.9.0 CLI revision.

## Library guide

| Topic | Where to look |
| --- | --- |
| Syntax and author review | [DSL reference](docs/DSL.md), [problem authoring](plugin/skills/sigaba/references/problem-authoring.md) |
| Typed goals and costs | [Submission.Goal](SigabaNeo/Trusted/Submission.lean), [primitives](docs/PRIMITIVES.md), [asymptotics](docs/ASYMPTOTIC.md) |
| Premises and later eligibility | [Assumptions](docs/ASSUMPTIONS.md), [Standings](SigabaNeo/Standings.lean) |
| Standard library | [Imports](SigabaNeoStd.lean), [encoding example](plugin/skills/sigaba/references/standard-library.md), [one-bit public-key encryption](SigabaNeoStd/Examples/README.md) |
| Other examples | [One-time pad](SigabaNeoStd/Foundations/OTP.lean), [polynomial hashes](SigabaNeoStd/Foundations/PolyUHF.lean), [separate predicate-encryption project](AdvancedEncryption/README.md) |
| Verification and review | [Trust boundary](docs/DESIGN.md), [pinned dependencies](docs/M0.md), [benchmark checks](docs/LEARNING.md) |

## Tests

With Core provisioned, the first command exercises the external package, approval,
migration, and installation with and without the plugin. The second runs all tests.

```sh
cd "$CORE"
./tests/run.sh -j 4 --inner 1 test_consumer test_project test_migration test_distribution
./tests/run.sh
```

`./tests/run.sh --list` prints units without building. Use `--serial` for sequential
discovery or `--changed=HEAD` for local changes. See [acceptance evidence](docs/ACCEPTANCE.md)
for the cases exercised and any outstanding checks.

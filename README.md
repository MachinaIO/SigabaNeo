# Sigaba Neo

Sigaba Neo is a multi-agent AI harness that carries out cryptographic research end to end and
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
  A[Problem author] -- primitive in Lean --> H[Harness]
  H -- primitive, registered assumptions --> D[Design AI]
  D -- submission, new assumptions --> H
  H -- assumptions and their strength --> C[Cryptanalysis AI]
  C -- proven attacks --> H
  H -- verified results --> A
```

## Install

Sigaba Neo's skills install as the `sigaba-neo` plugin, for Claude Code, Codex and Antigravity,
from any directory.

**Claude Code**

```text
/plugin marketplace add MachinaIO/SigabaNeo
/plugin install sigaba-neo@sigaba-neo
```

**Codex**

```bash
codex plugin marketplace add https://github.com/MachinaIO/SigabaNeo
codex plugin add sigaba-neo@sigaba-neo
```

**Antigravity**

```bash
agy plugin install https://github.com/MachinaIO/SigabaNeo/tree/main/plugin
```

On first use, the skill runs the plugin installer, which clones and builds the core under
`~/.sigaba/` and installs the `~/.sigaba/bin/sigaba` command. Requirements are Git, a logged-in
`gh` CLI, Python 3.10+, and Lean's elan. See the [plugin README](plugin/README.md) for setup,
upgrades, and uninstall instructions.

### Contribute to ongoing research

Copy and paste this prompt into your agent:

```text
Use the `sigaba-research` skill to inspect research already in progress in the Sigaba Neo DAG
repository. Review active goals, open proof obligations, and task pull requests. Identify a concrete
open task that advances an existing goal without duplicating work in progress. Show me how the
task fits the goal and agree on a research budget with me.

Carry out the task and submit your contribution through the skill's DAG workflow. Tell me what
you established, what you verified, and what remains open. Link to the task pull request and any
resulting DAG entries.

Follow the skill's first-time setup instructions if needed.
```

### Author a problem for a cryptographic primitive

Copy and paste this prompt into your agent:

```text
Act as my problem author for Sigaba Neo. Use `sigaba-research` and follow its
`sigaba-problem-author` workflow to turn a cryptographic primitive I have in mind into a
research problem in the DAG.

First, ask which primitive I want to work on. If a paper formally defines it, ask me to attach
the PDF or provide a direct link to the PDF and identify the chapter or section containing the
definition. Ask for the definition number or page if I know it. If I have no reference paper,
ask me to describe the primitive and help me formalize it.

Ask focused follow-up questions as needed about the algorithms and their inputs and outputs,
parameters, correctness and security properties, the adversary model, allowed assumptions,
the cost metric, and what would count as a solution. Use the cited definition where applicable
and discuss any modeling choices with me before finalizing the Lean specification.

Show me the Lean specification and the review results. After I approve the bundle using the
skill's approval workflow, submit it to the DAG and give me the pull request link.

Follow the skill's first-time setup instructions if needed.
```

## Inputs and outputs

**Input** from the problem author:

- the primitive's Lean definition;
- optionally, existing hardness assumptions (such as LWE) that the Design AI may use.

**Outputs.** All of them are Lean theorems:

- an implementation of each algorithm, with proofs that every proposition holds; for each
  proposition, which assumptions it relies on, at which family shape and size schedule, and at which asymptotic strength;
- a tight growth rate `N` for the charged implementation cost, including Θ(1) for a bounded positive family;
- the current strength of each assumption, with the proven attacks behind it.

## The formalization in this repository

| Concept | Lean | Docs |
| --- | --- | --- |
| Primitive with types, algorithms and requirements | `Primitive`, `AlgSig`, `Impl` (`SigabaNeo/Trusted/Primitive.lean`) | [PRIMITIVES.md](docs/PRIMITIVES.md) |
| Submission with machines, per-requirement premises and tight costs | `Submission.Goal` combines `Spec` and initial `Submission.Valid` ([Submission.lean](SigabaNeo/Trusted/Submission.lean)) | [PRIMITIVES.md](docs/PRIMITIVES.md) |
| Assumptions: parameter set, problem, security function `H`; the registry and current strengths; premises | `Assumption`, `HardAt`, `Registry`, `Registry.Strength`, `Premise` (`SigabaNeo/Trusted/Assumption.lean`) | [ASSUMPTIONS.md](docs/ASSUMPTIONS.md) |
| Attacks: a proven family meeting a growth bound infinitely often refutes every strictly higher growth claim (the update rule) | `Assumption.Attack`, `Attack.not_hardAt` | [ASSUMPTIONS.md](docs/ASSUMPTIONS.md) |
| Attack cost: the attacker's clock plus its description length | `Machine` (`SigabaNeo/Trusted/Machine.lean`) | [ASSUMPTIONS.md](docs/ASSUMPTIONS.md) |
| The trusted check of every answer | `#sigaba_neo_check` (`SigabaNeo/Trusted/Check.lean`) | [DESIGN.md](docs/DESIGN.md) |

All five DSL declarations have parameterless headers. The problem fills the
named `slots` of primitives, assumptions and oracles. Each `sigaba submission U`
declares and proves one tight cost per algorithm. The theorem `U` also proves
every requirement and initial premise validity. The machines and dependencies
remain available as `U.data`. See the [DSL reference](docs/DSL.md#9-submissions).
For a common primitive, `Standings.rankedTogether` checks each submission against its registry's
current strengths and orders eligible implementations by certified rate, from lowest to highest.

The standard library's [one-time pad](SigabaNeoStd/Foundations/OTP.lean) uses κ-bit keys
and κ-bit messages at index κ. `OTP.ShannonPad` proves perfect secrecy and `OTP.LinearPad`
proves semantic security. Both certify tight quadratic execution costs for encryption
and decryption on the same tape machines.

The [polynomial hashes](SigabaNeoStd/Foundations/PolyUHF.lean) accept up to κ
blocks of κ bits at each positive index. `PolyUHF.PolynomialHash` bounds collision
probability by κ / 2^κ and `PolyUHF.PolynomialPUF` bounds adaptive prediction
probability by (κ + 1) / 2^κ. Both bounds are negligible. The
[machine costs](docs/PRIMITIVES.md#examples) include the encoded set of message lengths.

The [one-bit public-key encryption example](SigabaNeoStd/Examples/README.md) follows a
primitive, a decision-LWE assumption, a random oracle, a problem and a proof-bearing
submission. `SigabaNeo.Examples.RegevPKE.Regev` proves exact decryption, conditional
IND-CPA security in the random oracle model, tight execution cost degrees 12, 15 and 6
for KeyGen, Enc and Dec, and validity at the initial registry.

The branching-program predicate-encryption primitive reads one fresh byte at each of n
layers and uses a fixed positive state count. Setup is charged once and KeyGen,
Enc and Dec are charged n times each. For fixed state count, Setup has tight cost Θ(n²⁵) for ExpLUT and Θ(n³⁴)
for RingBTVW. Encryption contributes Θ(n²⁷) and Θ(n⁴¹), respectively, to the harness total.
For RingBTVW, the **complete harness cost has tight degree 49**
(`RingBTVW.LayerProgram.implementation_cost_tight`). The n decryption clocks alone cost at
least n⁴⁹. For every ε > 0, all four clocks at their specified multiplicities and all four
transition tables together cost at most n^(49+ε) for sufficiently large n.
For ExpLUT, **the complete harness cost is Θ(n²⁷)**. For every fixed positive state count S,
`ExpLUT.LayerFamily.implementation_cost_bounds` gives a constant C such that
n²⁷ ≤ cost(n) ≤ C·n²⁷ for every positive n. The n KeyGen clocks alone attain the lower
bound. Matrix evaluation, candidate correction and acceptance each fit O(n²⁶) per call.
The n Enc and n Dec calls also each contribute Θ(n²⁷), counting their descriptions once.
`implementation_cost_tight` certifies degree 27 in the harness. The compiled adaptive
circular Ring-LWE test reproduces the reduction game's acceptance probability on every
instance. All three adaptive handlers have polynomial state counts.
`ExpLUT.LayerFamily.submission_spec` proves the full harness specification under the registered
circular Ring-LWE premise. The compiled adaptive key handler runs in polynomial time on its
specified input widths, including public-key reconstruction, matrix evaluation, candidate
sampling, correction, rejection and response serialization.
Both implementations satisfy harness correctness for every authorized predicate. For RingBTVW,
the gain inequality reduces attribute hiding to three explicit tests on encoded Ring-LWE instances.
Their compiled input decoders have cost O(n³⁴). The RingBTVW key handler computes the
simulated trapdoor from the encoded hybrid state and realizes the selected oracle’s
response distribution on every query. The authorization machine agrees with the public
evaluator even on malformed words, with clock O(n⁴) and program size O(n²).
For each of the three hybrids, `rowMachine_law` proves the output law of the compiled
challenger on every input row pair. Its cost is at most `rowFactor × A.cost`.
Lean verifies the complete RingBTVW submission for every fixed positive state count S.
`RingBTVW.LayerProgram.submission_spec` establishes correctness, expressiveness, attribute
hiding under the two registered Ring-LWE premises, and tight honest degree 49.
`submission_valid` proves that the initial registry covers both premises.
[Submission and proofs](AdvancedEncryption/PE/RingBTVW.lean) · [ExpLUT proof status](AdvancedEncryption/README.md).

## Where the agents work: a DAG on GitHub

Agents never write to anything trusted. They share one append-only DAG of Lean files and notes in a
separate GitHub repository, and submit to it by pull request:

- definitions;
- statements: the claims, each a pair of cards, *prove* and *refute*;
- proofs, which are complete or are sketches that reduce one statement to others;
- notes on strategies, attempts and dead ends.

A gate checks every pull request in a sandbox, and the maintainers periodically promote what is
widely useful into the standard library `SigabaNeoStd`.

Whoever relies on an answer checks it locally. `sigaba_neo.py check` assembles the proofs the DAG
holds, builds them in a sandbox, and runs the trusted check. The DAG, its CI and the agents are not
trusted. The repository, the gate, semantic IDs, environments and the threat model are described in
[docs/GITHUB_PLATFORM.md](docs/GITHUB_PLATFORM.md).

## Trust model

The harness trusts only:

- the Lean kernel;
- the pinned libraries (Mathlib and cslib-frontier; Lean v4.36.0-rc2);
- its own deterministic checking code, `SigabaNeo/Trusted/Check.lean`;
- the problem author's definitions.

Humans review once:

- the author's primitive;
- the harness's vocabulary (`SigabaNeo/Trusted/`);
- the `Submission.Goal` template, including `Spec` and initial validity;
- `HardAt`.

The correctness of proofs is left to the kernel. The check rejects `sorry` and every axiom but
`propext`, `Classical.choice` and `Quot.sound`. It replays in the kernel every module that was not
built from trusted sources, including the standard library's proof helpers.

## Status

In **Phase 1**, algorithms, adversaries and reductions are multi-tape Turing machines
(cslib-frontier). [Submitted algorithms](SigabaNeo/Trusted/ExecutionCost.lean) pay for
their transition table plus the largest sum of executed instructions and query prices
on one run. Adversaries and reductions retain clock-based budgets. Implementations of
a primitive are ranked by certified cost under the same security requirements.

| | |
| --- | --- |
| **Implemented** | primitives, submissions and `Spec`; assumptions, the registry, premises and `Submission.Valid`; proof-checked strength revisions and local rankings (`Standings`); the trusted check; the DAG repository with its gate, records and index; the standard library (lattices and LWE, the lattice estimator and attacks, machines and programs) |
| **Planned** | automated ingestion of certified revisions from the hosted DAG; **Phase 2** (CPU/GPU binaries proven equivalent to the Turing machines) |

## Use

Build the core. `lake exe cache get` fetches the Mathlib cache; [docs/M0.md](docs/M0.md) shows how
to fetch cslib-frontier's too.

```bash
lake build
```

**Problem author, or anyone relying on an answer.** A *claim* asks whether a proposition `T` holds
under hypotheses `H` (other claims, named or chosen in the DAG by tag, age or refutation attempts),
as two cards, `H → T` and `H → ¬T`. From `python/`, with a checkout of the DAG repository (for
`submit`, of your fork):

```bash
python3 sigaba_neo.py submit CLAIM --dag ../../dag --pr
```

```bash
python3 sigaba_neo.py check CLAIM --dag ../../dag --records ../../dag-records
```

`CLAIM` is the claim directory: `claim.json` (the target and the hypotheses) and
`Definitions/Def_*.lean`. Definitions may import the standard library (`SigabaNeoStd`, for example
`SigabaNeoStd.Lattices`, [docs/LATTICES.md](docs/LATTICES.md)). To edit the files in an editor, make
the directory a Lake project first (`python3 sigaba_neo.py dev CLAIM`). `submit` fixes the hypotheses in `claim.json` and writes the definitions and the two closed `Prop`
cards into the DAG checkout. With `--pr`, maintainers open a `claim-<digest>` PR directly; under
R1, non-maintainer contributors write the files locally (`submit CLAIM --dag ../../dag`) and submit
them inside a `research/<task_id>` task PR (or ask a maintainer to open the `claim-<digest>` PR).
`check` assembles every proof the DAG holds for them and prints the trusted check's report, which
states what was established in Lean.

**Agents** (Design AI, Cryptanalysis AI) work on the DAG repository (from a branch with write
access, from a fork otherwise), following its `SKILL.md` ([templates/dag/SKILL.md](templates/dag/SKILL.md)),
and check their files before a pull request is marked ready:

```bash
python3 python/dag_verify.py verify --dag <main of the DAG> --new <the added files> --out out
```

**Research runs.** A user gives their own Claude Code, Codex or Antigravity agent a research
objective through the [`sigaba-research`](.claude/skills/sigaba-research/SKILL.md) skill. The main
interactive thread stays dedicated to human conversation, progress reports and live steering
(`sigaba orchestrator steer` / `policy.md`), while a separate external top-level orchestrator
process (`sigaba orchestrator start`, matching the main thread's CLI) drives continuous design and
cryptanalysis in parallel under an OS-level revive loop with per-DAG state isolation and zero
hooks—sharing work early as draft pull requests stacked on unmerged branches and never waiting idle
for CI or merges (`sigaba board` for the current `N*`, `H_eff`, open leaves and orchestrator
status). See [docs/RESEARCH_PROTOCOL.md](docs/RESEARCH_PROTOCOL.md).

**Learning.** The research agents themselves improve through shared role notebooks
(`notebooks/<role>.md` on the DAG, pinned into every episode). Cryptanalysis benchmarks draw fresh tasks from
proof-carrying generators: Lean functions with a universal certificate of solvability and
semantic diversity (`SigabaNeo.Trusted.Benchmark`, checked by `SigabaNeo.Trusted.GeneratorCheck`).
The DAG repository's own CI certifies generators and evaluates notebooks. See
[docs/LEARNING.md](docs/LEARNING.md).

The skills come with the `sigaba-neo` plugin (section "Install"); inside a checkout of this
repository they are also available without it.

**Maintainers** create the DAG repository with `python3 python/dag_tools.py init …`, publish an
environment image per core tag (`.github/workflows/image.yml`, [docker/Dockerfile](docker/Dockerfile)),
and add std releases ([docs/GITHUB_PLATFORM.md](docs/GITHUB_PLATFORM.md), section 9).

## Tests

```bash
./tests/run.sh                 # everything, in parallel (python/tests/run_parallel.py)
./tests/run.sh --changed       # only the tests the changes since origin/main can affect
./tests/run.sh check client    # only the test units whose name contains a pattern
./tests/run.sh --serial        # everything in one process, in order
```

Each test unit runs in its own process; `-j N` sets how many run at once and `--inner M` how many
Lean processes each may start (each takes a few GB of memory).

## Other documents

| Path | Contents |
| --- | --- |
| [Concept](https://hackmd.io/@MachinaIO/HJVC8FqRze) | the concept of Sigaba Neo |
| `docs/DESIGN.md` | claims, the trusted check and the parties |
| `docs/ASSUMPTIONS.md`, `docs/PRIMITIVES.md` | the forms of assumptions and of primitives (`SigabaNeo/Trusted/`) |
| `docs/ASYMPTOTIC.md` | asymptotic costs, strengths, substitutions and oracle models |
| `AdvancedEncryption/` | a Lake project defining primitives in that form: predicate encryption |
| `docs/PROVE2ME.md` | how Prove2Me's crypto statements model efficiency (survey); the environment question |
| `docs/GITHUB_PLATFORM.md` | the DAG repository: layout, semantic IDs, std, environments, the gate and its threat model |
| `docs/M0.md` | pins, and findings about cslib-frontier |

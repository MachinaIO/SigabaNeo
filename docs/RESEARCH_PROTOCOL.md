# The research protocol

This document specifies how research runs on a Sigaba-Neo DAG: the DAG's node kinds and the
quantities derived from them, research goals, the continuous research loop, and what the gate
checks. The design rationale and the components that were removed are in
[UNHOBBLED_HARNESS.md](UNHOBBLED_HARNESS.md). The operational instructions for agents are the
skills: [`sigaba-research`](../.claude/skills/sigaba-research/SKILL.md),
[`sigaba-dag`](../.claude/skills/sigaba-dag/SKILL.md) and
[`sigaba-problem-author`](../.claude/skills/sigaba-problem-author/SKILL.md).

The words MUST, MUST NOT, SHOULD and MAY are used as in RFC 2119.

Principles: research runs on the user's subscriptions, using the official CLIs (Claude Code,
Codex, Antigravity). The user's interactive session acts as a lightweight **Main UI & Control
Plane** (conversation, progress reporting, live steering), while a separate top-level
**Orchestrator** agent runs in an external OS-level revive loop (`sigaba orchestrator`) using the
same CLI provider, delegating Design and Cryptanalysis work to its own native subagents. No
task FSM, per-tool hook policing, or forced session resets restrict the agents: the supervisor
enforces only liveness, per-DAG state isolation, and reliable steering delivery. The Lean DAG
itself is the research graph (AND = a sketch's hypotheses, OR = multiple solutions of one
proposition), with no `sorry` anywhere in the DAG. Design minimizes submission cost `N`,
cryptanalysis minimizes attack cost `c`, and proven attacks lower effective strengths `H_eff` and
invalidate the submissions that relied on them. Final trust rests on the gate and
`sigaba_neo.py check`.

## 1. Terms

| Term | Meaning |
| --- | --- |
| **DAG** | The Lean nodes of the DAG repository: definitions, solutions, notes (section 2) |
| **Proposition** (or **statement**) | A closed `Prop` definition (`def N : Prop := …`, no parameters, no universe parameters, not `@[irreducible]`) declared in `dag/Definitions/`, referenced as `prop:<LeanName>` |
| **Solution** | A proof, a disproof or a sketch of one proposition (`dag/Solutions/<slug>/Sub_<id>.lean`) |
| **Goal** | A research objective (a primitive to make cheaper, an assumption to attack, or statements to settle), recorded as a note (section 3) |
| **Effective strength** `H_eff` | Current bits of an assumption at parameters `p`: `min(H₀(p), min { c \| Proved(a.Attack p c) })`. Derived from `records`; only decreases (section 2.4) |
| **Best cost** `N*(G)` | Minimum `u.maxCost` (the largest claimed algorithm cost) among `Proved` submissions of a primitive that are still valid at current `H_eff`, or `∞` if none (section 2.4) |
| **Leaf** | An `Open` statement reachable from a non-invalidated, non-dominated root through solution hypotheses, with no solution at all |
| **Main UI** | The user's interactive agent session: dedicated to human Q&A, progress reports, and live steering (`policy.md` / `sigaba orchestrator steer`) |
| **Orchestrator** | A separate top-level agent process (`sigaba orchestrator`) running the same CLI provider (`claude`, `codex`, or `antigravity`) under an OS-level revive loop with per-DAG state isolation (section 4) |
| **Worker** | A native subagent the orchestrator starts for a piece of work; it has no special protocol |
| **Board** | `sigaba board`: the deterministic snapshot of `N*`, `H_eff`, open leaves, open PRs, workers, orchestrator status and notes |

## 2. The DAG

### 2.1 Node kinds

There are three node kinds (no separate `Theorems/` or `Statements/` directory):

```
dag/Definitions/Def_<name>.lean    + .json   all Lean definitions (vocabulary, primitives, assumptions, implementations, and closed `Prop` propositions)
dag/Solutions/<slug>/Sub_<id>.lean + .json   proofs, disproofs, sketches of a closed `Prop` constant
dag/Notes/<slug>.md                          prose (goals, strategies, dead ends, research notes)
```

`<slug>` is the target proposition's Lean name with `.` replaced by `_`. Note references
write `definition:<file_stem>` for a definition file and `prop:<LeanName>` for a closed `Prop`
constant declared in `dag/Definitions/`.

| Kind | Shape the gate checks | May import |
| --- | --- | --- |
| Definition | builds; no `sorry`; no forbidden declaration (`axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`, `partial`); its semantic ID is new, and every closed `Prop` constant it declares has a new body semantic ID | std, core, definitions |
| Solution | declares `theorem solution : T`, where `T` is one of the forms below and `X, H₁ … Hₙ` are closed `Prop` definitions declared in `dag/Definitions/`; no `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`; kernel replay; its normalized text is new for `X` | std, core, definitions |
| Note | freeform Markdown; front matter (`title`, `refs`, `supersedes`, `tags`), when present, is valid and its referenced nodes exist | — |

A **valid target proposition** is any constant `def N : Prop := …` declared in `dag/Definitions/`
that is closed (no value parameters, no universe parameters) and not `@[irreducible]`. Parameterized
predicates such as `Correct : Universe → Params → Impl sig → Prop` or `SubmissionProp : Submission P R → Prop`
take arguments and are therefore vocabulary, never targets.

Solution types, where `X` is the solution's own target proposition and `H₁ … Hₙ` are other valid
target propositions, pairwise distinct and different from `X`:

```lean
theorem solution : X                     -- proof
theorem solution : H₁ → … → Hₙ → X       -- sketch: X follows from H₁ ∧ … ∧ Hₙ
theorem solution : ¬ X                   -- disproof (no hypotheses)
```

The gate reads the hypotheses from the type, not from the proof term. A proof that unfolds a
proposition does so with `unfold` or `show`; propositions are ordinary (semi-reducible) definitions.
Keeping propositions inside `dag/Definitions/` also matches `SigabaNeo/Trusted/Check.lean` (which
loads targets and hypotheses from `Definitions/Def_*.lean`) and allows a submission `u` and its
`Submission.Goal P as u` proposition to live in the same file. The latter unfolds to
`Spec P (Registry.of as) u ∧ u.Valid (Registry.initial as)`. Because `Cone(G)` follows only
solution hypothesis edges (`H₁ → … → Hₙ → X`), a `Prop` definition may freely reference another
`Prop` definition in its body without confusing the proof tree.

### 2.2 Edges, status and the tree

Edges are Lean imports (and `refs` for notes). The DAG is append-only and therefore acyclic.

Status, per environment, derived from the records:

- a statement is `Proved` when one of its counting solutions has only `Proved` hypotheses (a
  proof has none);
- `Disproved` when a disproof counts;
- `Open` otherwise (`Unchecked` when no definition record exists in the environment; `Drifted` when the proposition's semantic ID changed).

A sketch is an AND node (all hypotheses are needed); several solutions of one statement are OR
alternatives. For a goal `G` with active roots `R` (defined by goal kind in section 3):

- `Cone(G)` = the goal's anchor (primitive or assumption, if any), the statements reachable from `R`
  by "statement → its solutions → their hypotheses", and the assumption definitions referenced by
  them;
- `leaves(G)` = the `Open` statements reachable from non-invalidated, non-dominated roots of `G`
  (section 2.4) that have no solution.

Example:

```
WE_Capped_submission                     root, Open
 ├─ Sub_routeA : LeafEnc → NodeSim → CostBound → WE_Capped_submission     (AND)
 │    LeafEnc      Proved
 │    NodeSim      Open
 │     └─ Sub_sim : MaskLemma → RankBound → NodeSim
 │          MaskLemma  Open, no solution  → leaf
 │          RankBound  Proved
 │    CostBound    Open, no solution     → leaf
 │    (imports Def_RouterAssumption, tagged assumption)
 └─ Sub_routeB : …                                                         (OR)
```

### 2.3 Structured claims extracted by `dag_verify`

Alongside `#sigaba_neo_platform_semantic`, `dag_verify` runs `#sigaba_neo_platform_inspect` on each
statement's elaborated body and records its structured kind when it matches a trusted form
(`SigabaNeo/Trusted/Submission.lean`, `SigabaNeo/Trusted/Assumption.lean`):

| Structured kind | Lean form of statement body | Extracted metadata (stored in `records`) |
| --- | --- | --- |
| **`submission`** | `Submission.Goal P as u` or its unfolded conjunction | Primitive and registry, submission `u`, per-algorithm `cost` (`N` is null), and the assumption, shape, size substitution and requested rate of each premise |
| **`attack`** | `a.Attack p c` | assumption `a`, parameter `p_id`, concrete attack cost exponent `c : ℕ` |
| **`attack_family`** | `∀ p, cond p → a.Attack p (f p)` | assumption `a` (parametric family; instantiated at concrete `p` by a short `attack` statement) |
| **`refute_premise`** | `¬ a.HardAt p k` | assumption `a`, parameter `p_id`, refuted bits `k : ℕ` |

A `submission` statement may be proved by a two-hypothesis sketch `Spec P R u → u.Valid (Registry.initial as) → SubmissionClaim`,
so `Spec P R u` (which never mentions strengths) and `u.Valid (Registry.initial as)` remain separate
sub-statements and neither needs to import the other.

Records remain untrusted bookkeeping for the board and the gate; `sigaba_neo.py check` verifies
`Spec` and initial validity (`u.Valid (Registry.initial as)`) directly in the Lean kernel from the
assembled claim cards and proof DAG. Current registry validity against later proved attacks
(`H_eff`) is derived separately by the index and gate from `main` and `records`.

### 2.4 Effective strengths, invalidation and records

Everything below is derived deterministically from `main` and `records` (never edited by hand):

- **Effective strength `H_eff(a, p)`**: starts at `H₀(a, p) = a.H p` (as certified by `u.Valid (Registry.initial as)`),
  and is bounded above by every `Proved` concrete `attack` (`c`) and below every `Proved`
  `refute_premise` (`k - 1`) for `(a, p_id)`:
  `H_eff(a, p) = min(H₀(a, p), min { c | Proved(a.Attack p c) }, min { k - 1 | Proved(¬ a.HardAt p k) })`.
  Strength only ever goes down, and only through Lean-verified proofs.
- **Submission validity**: a `submission` statement `u` is **currently valid** iff none of its
  premises `(n, p_id, k)` violates `H_eff` (`k ≤ H_eff(n, p_id)`). Otherwise `u` is
  **Invalidated**, pointing to the breaking `Proved` attack statement(s). Note that `Spec P R u`
  remains `Proved` in Lean; only `u`'s validity at the current registry strengths changes.
- **Best valid cost `N*(G)`**: for a `primitive` goal `G`, the minimum `u.maxCost` over all `Proved` and
  currently valid submissions of `G` (or `∞` when none exists, including right after an attack
  invalidates the previous best).
- **Dominated candidates**:
  - an `Open` submission `u` of `G` with `u.maxCost ≥ N*(G)` is **dominated** unless it uses a strictly
    different set of assumptions (kept as a backup route when its PR or a note says so);
  - an `Open` concrete attack `a.Attack p c` with `c ≥ H_eff(a, p)` is **dominated**.

Dominated and invalidated open candidates are not worth new work; `sigaba board` leaves them out
of its open leaves.

## 3. Goals

A goal is a note in `dag/Notes/` (conventionally `goal-<slug>.md`, tag `research-goal`) that names
the definitions and statements it is about and never restates Lean content. There are three kinds:

| Kind | Objective | Anchor | Active roots | Done when |
| --- | --- | --- | --- | --- |
| **primitive** | minimize cost | a primitive `(P, R, as)` | all non-invalidated `submission` statements for `(P, R)` | `N*(G) ≤ threshold`, or never for an open-ended goal |
| **assumption** | lower strength | an assumption `a` (optionally parameters) | all non-dominated `attack`, `attack_family` and `refute_premise` statements for `a` | `H_eff ≤ threshold`, or never while `H_eff > 0` for an open-ended goal |
| **statement** | prove, refute or decide | one or more statements | those statements | all are `Proved` or `Disproved` |

A goal note MAY carry a `sigaba-goal-v2` JSON block (`kind`, `roots`, `definitions`, `objective`,
`policy`, `parent`) for tools that read it; the gate does not require one. `policy` is free text
and never Lean-verified. A goal is not edited after it merges: a change is a new goal note that
names the old one as its parent.

Work whose result mechanically advances a goal (a new submission for its primitive, an attack on an
assumption it relies on, a proof or sketch of a statement in its tree) belongs to that goal. A
different question (another primitive, an extended registry `R'` introducing a new assumption, a
separate open problem) is a new goal. Goals and the definitions of a primitive are written by the
problem author (`sigaba-problem-author`); research MAY start on them while their pull request is
still open.

## 4. The continuous research loop

Human interaction and research execution are cleanly separated:

- **Main UI** (the interactive chat thread) focuses exclusively on conversing with the human,
  reporting concise deltas from `sigaba board` and `sigaba orchestrator status`, and sending live
  steering directives (`sigaba orchestrator steer` / `policy.md`).
- **Orchestrator** (`sigaba orchestrator start`) runs as a separate top-level CLI session
  (`claude`, `codex`, or `antigravity`, matching the Main UI's CLI) wrapped in a lightweight
  OS-level revive loop. It keeps design and cryptanalysis moving at the same time:

- **Design** builds or optimizes submissions (`N < N*`), closes open leaves of promising
  sketches, and redesigns after an attack invalidates a submission (re-parameterizing, switching to
  another assumption in `R`, or proposing a new goal over an extended registry `R'`).
- **Cryptanalysis** proves attacks below the current effective strength (`c < H_eff`) on the
  assumptions that live submissions rely on, prioritizing premises whose break would invalidate a
  submission, and instantiates proved `attack_family` results at the concrete parameters in use.
  A newly registered assumption SHOULD be attacked as soon as it appears.

### 4.1 Working asynchronously

- `dag/` is append-only, so work MAY be stacked on unmerged pull request branches: a follow-up
  lemma, proof or attack branches from the PR that introduces what it needs. When the earlier PR
  merges, `sigaba automerge` updates the stacked branch and the identical files resolve cleanly.
- Open a **draft** PR as soon as there is something to share; mark it **ready** once
  `sigaba verify` passes locally. Record strategies and dead ends as notes in `dag/Notes/`.
- An open draft PR shows other agents and machines that a route is being worked on. Parallel work
  on the same target with different approaches is allowed; read the open PRs (the board lists them)
  and choose a distinct route.

### 4.2 No idle waiting

Agents MUST NOT wait idle. When something is not ready (a gate or CI run, a merge, a review, a
running subagent, a rate limit), the orchestrator switches at once to work that does not depend on
it, does the blocked step itself when it can, and lets completion notifications and the recurring
check-in bring the result back. It does not sleep, poll or end its turn in order to wait, and it
asks the user only about choices that are really theirs, continuing with independent work while
the question is open.

### 4.3 Loop enforcement, isolation, and agent-managed context

- **OS-level revive loop (zero hooks)**: whenever the orchestrator's turn ends normally while the
  run is neither paused nor stopped, `sigaba orchestrator` wakes and resumes the same orchestrator
  session (`--resume`), appending only a terse delta prompt + `sigaba board` snapshot to preserve
  KV prompt-cache hits. Because the orchestrator is a top-level CLI process (not a nested
  subagent), it retains full native subagent capabilities across Claude Code, Codex, and
  Antigravity. In environments whose sandbox reaps detached children when a tool command exits,
  run `sigaba orchestrator start --foreground` inside a persistent background runner or host
  terminal.
- **Per-DAG state isolation & exclusive lock**: local state (`orchestrator.json`, `goal.md`,
  `policy.md`, `inbox.jsonl`, `workers/*.json`, `orchestrator.lock`) is automatically scoped per
  DAG checkout (`~/.sigaba/unhobbled/dags/<slug>-<hash>/`, overridable with `--state-dir`). An
  exclusive file lock ensures at most one orchestrator runs per DAG, and every provider turn runs
  in its own process group for clean timeout/stop teardown.
- **Advisory progress tracking & agent-managed rotation**: the supervisor never forces session
  resets on arbitrary turn counts or idle counts (preserving warm KV caches). If observable board
  state (`HEAD`, open PRs, notes, workers) has not changed across consecutive cycles, it adds a
  short factual advisory note. Session rotation occurs only on provider context/session errors, an
  explicit `sigaba orchestrator rotate`, or when the orchestrator itself writes `handoff.md`.
- **Reliable steering & crash visibility**: directives sent via `sigaba orchestrator steer` are
  only marked delivered after a turn succeeds (preserved and retried on provider failure), and
  unexpected supervisor crashes are recorded as `status="crashed"` with `last_error`.
- All durable state lives in the DAG repository (`main`, `records`, open PRs and notes). A
  rotated or restarted orchestrator resumes seamlessly from `sigaba board` and `goal.md`.

## 5. The gate

The DAG repository's `gate` workflow checks every pull request that is ready for review (drafts
are not checked). Anyone with GitHub permission to open a PR on the repository may submit; there is
no allowlist and no required branch name, commit message or summary note.

- **Precheck.** The PR only adds regular files under `dag/` on the layout of section 2.1 (nodes are
  never changed, renamed or deleted), within the size limits, with allowed imports that exist on
  `main` or in the PR; a `.json` metadata file accompanies its `.lean` file; a note's front matter,
  when present, is valid and its `refs` and `supersedes` exist.
- **Verification.** Every added node is verified in a sandbox (`--network none --read-only`,
  unprivileged Lean user): it builds, has no `sorry` and no forbidden declaration, uses only the
  axioms `propext`, `Classical.choice` and `Quot.sound`, passes kernel replay, and is new.
  Structured claims (section 2.3) are extracted for `records`.
- **Decision.** In addition, every new `submission` statement MUST be valid at the current
  `H_eff` on `main` (no premise `(n, p_id, k)` with `k > H_eff(n, p_id)`), and every `prop:`
  reference in a note MUST name a verified closed `Prop`.
- **Merge.** Branch protection on `main` requires the gate's check, so even the admin can merge
  only verified PRs. The admin named in `meta/config.json` MAY run `sigaba automerge`, which
  merges passing ready PRs and updates stacked branches that fall behind.

Final submissions and attacks SHOULD use the harness-generated target statements
(`sigaba statement`), so their meaning does not depend on hand-written `Prop` wrappers.

## 6. Commands

```
sigaba board --dag DIR [--repo O/R] [--json | --serve]   the research board (Markdown, JSON, or a local web UI)
sigaba orchestrator {start,status,logs,steer,pause,resume,rotate,stop,worker-update} ...
                                                          separate external orchestrator supervisor & control plane
sigaba statement {submission,attack,refute-premise,bind-check} ...
                                                          deterministic target statements and binding checks
sigaba verify --dag BASE --new NEW --out OUT              local Lean verification, as the gate runs it
sigaba automerge --repo O/R [--dag DIR]                   the admin's local auto-merger
sigaba doctor                                             checks git, gh, python3, lake, and agent CLIs
sigaba skills sync                                        syncs .claude/skills/ to .agents/skills/ and plugin/skills/
```

`sigaba` is `python3 python/sigaba_research.py`.

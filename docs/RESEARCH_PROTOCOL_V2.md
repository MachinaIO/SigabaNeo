# The research protocol, v2

**Status:** implemented in this repository (`SigabaNeo/Platform*`, `python/dag.py`,
`python/dag_verify.py`, `python/dag_tools.py`, `python/research/`, `python/sigaba_research.py`,
`schemas/`, `.claude/agents/sigaba-worker.md`, `.claude/skills/`). There is no backward
compatibility: the existing DAG is migrated once (section 11).

The words MUST, MUST NOT, SHOULD and MAY are used as in RFC 2119.

## 0. Why v2

v1.3 was used for 172 tasks on one goal (2026-11-27 to 2026-11-30). The execution layer worked
(dispatch, draft PRs, verification, finalize). The layer meant to structure research was almost
unused or bypassed:

| Observed under v1.3 | v2 answer |
| --- | --- |
| The only goal had `targets: []`, so no sketch tree, no open leaves, no derived work; all 172 tasks pointed at one definition | Every goal is anchored (`primitive`, `assumption`, or `statement` with non-empty roots); a task targets one node of `Cone(G)` and new open propositions must connect to a root (sections 2, 3, 4, 7) |
| Plans and candidates: 0 posted. `organize`: 0 tasks. Derived work: 0 items | Removed. The Lean DAG itself is the research graph (AND = a sketch's hypotheses, OR = several solutions of one statement) |
| 142 of 172 tasks had exactly one episode; 123 `successor_of` links | A task is one worker run by default; `resume` remains for the exception |
| Tasks created with `task create`, bypassing the queue; worker prompts written by hand; Codex workers reused 138 times through follow-ups | One entry point (`propose`), and hooks that inject the canonical prompt and refuse follow-ups (section 8) |
| Periodic checkpoints produced about 7,300 remote writes; run budgets were never recorded (`used` = 0) | No periodic checkpoints or runs; one comment per worker run; a deadline per dispatch, enforced by hooks |
| Theorem nodes end in `sorry`; a solution restates its theorem's statement | Propositions are closed `Prop` definitions in `dag/Definitions/`; solutions are typed by name; no `sorry` anywhere in the DAG (section 2) |
| Research halted once a single proof or attack succeeded; strength drops from attacks were manual and did not trigger redesign | Continuous closed loop: design minimizes cost `N`, cryptanalysis minimizes attack cost `c`, and proven attacks lower `H_eff` and trigger automatic redesign (sections 2.3–2.4, 3, 4.3, 5.2) |

Principles: the agents run on the user's subscriptions, inside the official apps (Claude Code,
Codex, Antigravity), as the user's own interactive session with its native subagents. The
controller never starts a model process. Final trust is unchanged: the gate and
`sigaba_neo.py check`.

## 1. Terms

| Term | Meaning |
| --- | --- |
| **DAG** | The Lean nodes of the DAG repository: definitions, solutions, notes (section 2) |
| **Proposition** (or **statement**) | A closed `Prop` definition (`def N : Prop := …`, no parameters, no universe parameters, not `@[irreducible]`) declared in `dag/Definitions/`, referenced as `prop:<LeanName>` |
| **Solution** | A proof, a disproof or a sketch of one proposition (`dag/Solutions/<slug>/Sub_<id>.lean`) |
| **Goal** | A registered research objective (`primitive`, `assumption`, or `statement`), its objective and policy (section 3) |
| **Effective strength** `H_eff` | Current bits of an assumption at parameters `p`: `min(H₀(p), min { c \| Proved(a.Attack p c) })`. Derived from `records`; only decreases (section 2.4) |
| **Best cost** `N*(G)` | Minimum `u.N` among `Proved` submissions of a `primitive` goal `G` that are still valid at current `H_eff`, or `∞` if none (section 2.4) |
| **Tree of a goal** `Cone(G)` | The active roots of `G`, all statements reachable from them through solution hypotheses, the goal's primitive or assumption anchor, and the assumption definitions referenced by active submissions (sections 2.2, 3) |
| **Leaf** | An `Open` statement of `Cone(G)` belonging to a non-invalidated, non-dominated root with no solution at all |
| **Task** | One bounded unit of work by one worker, on one target node, with one pull request (section 4) |
| **Backlog** | The tasks in state `planned` |
| **Dispatch** | One worker run of one task: an ID, a deadline, the canonical prompt (section 5) |
| **Report** | The file a worker writes at the end of its run (section 6) |
| **Orchestrator** | The user's interactive agent session: agrees on goals, proposes tasks, dispatches, reads reports |
| **Worker** | A native subagent of the orchestrator that runs exactly one dispatch |
| **Controller** | `sigaba` (`python/sigaba_research.py`): IDs, worktrees, Git and GitHub, verification, hooks |

## 2. The DAG

### 2.1 Node kinds

There are three node kinds (no separate `Theorems/` or `Statements/` directory):

```
dag/Definitions/Def_<name>.lean    + .json   all Lean definitions (vocabulary, primitives, assumptions, implementations, and closed `Prop` propositions)
dag/Solutions/<slug>/Sub_<id>.lean + .json   proofs, disproofs, sketches of a closed `Prop` constant
dag/Notes/<slug>.md                          prose (goals, task summaries, research notes)
```

`<slug>` is the target proposition's Lean name with `.` replaced by `_`. Note and task references
write `definition:<file_stem>` for a definition file and `prop:<LeanName>` for a closed `Prop`
constant declared in `dag/Definitions/`.

| Kind | Shape the gate checks | May import |
| --- | --- | --- |
| Definition | builds; no `sorry`; no forbidden declaration (`axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`, `partial`); its semantic ID is new, and every closed `Prop` constant it declares has a new body semantic ID | std, core, definitions |
| Solution | declares `theorem solution : T`, where `T` is one of the forms below and `X, H₁ … Hₙ` are closed `Prop` definitions declared in `dag/Definitions/`; no `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`; kernel replay; its normalized text is new for `X` | std, core, definitions |
| Note | front matter (`title`, `refs`, `supersedes`, `tags`); referenced nodes exist | — |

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
`Spec P R u ∧ u.Valid H₀` proposition to live in the same file. Because `Cone(G)` follows only
solution hypothesis edges (`H₁ → … → Hₙ → X`), a `Prop` definition may freely reference another
`Prop` definition in its body without confusing the proof tree.

### 2.2 Edges, status and the tree

Edges are Lean imports (and `refs` for notes). The DAG is append-only and therefore acyclic.

Status, per environment, derived from the records as in v1.3:

- a statement is `Proved` when one of its counting solutions has only `Proved` hypotheses (a
  proof has none);
- `Disproved` when a disproof counts;
- `Open` otherwise (`Unchecked` and `Drifted` as in v1.3).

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
| **`submission`** | `Spec P R u ∧ u.Valid (Registry.initial as)` | primitive `(P, R)`, submission `u`, cost bound `N = u.N`, and premises `[(n, p_id, k), …]` where `p_id` is the semantic ID of `(n, p)` |
| **`attack`** | `a.Attack p c` | assumption `a`, parameter `p_id`, concrete attack cost exponent `c : ℕ` |
| **`attack_family`** | `∀ p, cond p → a.Attack p (f p)` | assumption `a` (parametric family; instantiated at concrete `p` by a short `attack` statement) |
| **`refute_premise`** | `¬ a.HardAt p k` | assumption `a`, parameter `p_id`, refuted bits `k : ℕ` |

A `submission` statement may be proved by a two-hypothesis sketch `Spec P R u → u.Valid (Registry.initial as) → SubmissionClaim`,
so `Spec P R u` (which never mentions strengths) and `u.Valid (Registry.initial as)` remain separate
sub-statements and neither needs to import the other.

Records remain untrusted bookkeeping for scheduling and the gate; `sigaba_neo.py check` verifies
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
- **Best valid cost `N*(G)`**: for a `primitive` goal `G`, the minimum `u.N` over all `Proved` and
  currently valid submissions of `G` (or `∞` when none exists, including right after an attack
  invalidates the previous best).
- **Dominated candidates**:
  - an `Open` submission `u` of `G` with `u.N ≥ N*(G)` is **dominated** unless it uses a strictly
    different set of assumptions (kept as a backup route if explicitly marked in its task scope);
  - an `Open` concrete attack `a.Attack p c` with `c ≥ H_eff(a, p)` is **dominated**.

Dominated and invalidated open candidates do not generate leaf tasks.

## 3. Goals

A goal is a note `dag/Notes/goal-<fingerprint>.md` (tag `research-goal`) with one
`sigaba-goal-v2` block. There are three goal kinds, matching the three kinds of research:

| `kind` | `objective.kind` | Anchor fields | Active roots of `G` | Stopping condition |
| --- | --- | --- | --- | --- |
| **`primitive`** | `minimize_cost` | `definitions` names a primitive `(P, R, as)`; `roots: []` allowed | All non-invalidated `submission` statements for `(P, R)` on `main` | `N*(G) ≤ threshold` if `threshold ≠ null`; **never** if `threshold == null` (infinite cost-reduction loop) |
| **`assumption`** | `lower_strength` | `definitions` names an assumption `a` (plus optional `params`); `roots: []` allowed | All non-dominated `attack`, `attack_family` and `refute_premise` statements for `a` on `main` | `H_eff ≤ threshold` (or `0`) if bounded; **never** while `H_eff > 0` and `threshold == null` (infinite attack-cost-reduction loop) |
| **`statement`** | `prove \| refute \| decide` | `roots` names one or more statements (MUST be non-empty) | The listed `roots` | All `roots` are `Proved` or `Disproved` |

Example (`primitive` goal):

```json
{
  "schema": "sigaba.goal.v2",
  "kind": "primitive",
  "title": "Post-quantum WE for NAND Circuit-SAT (minimize cost)",
  "roots": [],
  "definitions": ["definition:WE_CircuitSAT_Capped"],
  "objective": {"kind": "minimize_cost", "threshold": null},
  "policy": {"forbidden_routes": ["iO"], "intent": "…"},
  "parent": null
}
```

- `definitions`: the definitions that fix the meaning (`primitive` or `assumption` definitions);
  the goal does not restate Lean content.
- `roots`: MUST be non-empty for `kind: statement`. For `primitive` and `assumption` goals, roots
  grow dynamically as new submissions and attacks are registered (section 2.3); initial seed roots
  MAY still be listed.
- `objective.threshold`: an integer target (`N` for `minimize_cost`, `c` for `lower_strength`) or
  `null` for open-ended continuous minimization.
- `policy`: free text, labelled as policy everywhere, never Lean-verified.
- `parent`: the goal this one refines or branches from (e.g., an extended registry `R'` adding a
  new assumption when existing ones in `R` are broken or too costly).

The fingerprint is `sha256` of the canonical JSON of every field except `title`. Goal notes are
never edited; a change is a new goal with `parent`.

**`Cone(G)` by goal kind:**

- For `primitive`: the primitive definition `(P, R)` itself (as the target for proposing a new,
  cheaper or redesigned submission), plus the statement cones of all active `submission` roots,
  plus all assumption definitions (and concrete `(a, p_id)` premise points) referenced by active
  submissions.
- For `assumption`: the assumption definition `a` (as the target for proposing a new or cheaper
  attack), plus the statement cones of all active attack roots.
- For `statement`: the statement cones of `roots`, plus the assumption definitions they import.

**A target node versus a child goal.** Work whose result, once proved, mechanically advances the
goal (a new submission for `(P, R)`, an attack on an assumption in `Cone(G)`, or a proof/sketch on
a statement in `Cone(G)`) is a task of that goal. A different question (another primitive, an
extended registry `R'` introducing a new assumption, or a separate open problem) is a child goal
with `parent`.

Registration: `goal prepare` → independent review (`sigaba-problem-author`) → `goal review`
(mechanical checks) → `goal register` (an administrative PR), as in v1.3. A child goal that adds
no definition skips the independent review and needs only `goal review`.

## 4. Tasks

### 4.1 Descriptor

```json
{
  "schema": "sigaba.task.v2",
  "task_id": "<uuid>",
  "goal": "<goal fingerprint>",
  "target": "prop:… | definition:…",
  "target_params": null,
  "target_bound": null,
  "domain": "design",
  "title": "Reduce cost below 2^677",
  "scope": "Construct a new Submission P R valid at current H_eff with N < 2^677 (complete proof or sketch).",
  "related": [{"task": "<uuid>", "relation": "successor_of"}]
}
```

- `target`:
  - a statement in `Cone(G)` (a root, an inner node or a leaf),
  - for a `primitive` goal (`domain: design`): the primitive definition `(P, R)` when proposing a
    new submission (initial construction, cost reduction below `N*(G)`, or redesign after
    invalidation),
  - for `domain: cryptanalysis`: an assumption definition in `Cone(G)` (optionally narrowed by
    `target_params`: a concrete parameter `p_id` from an active submission's premise or the goal).
- `target_bound`: optional integer benchmark the task aims to beat (`< N*(G)` for design cost
  minimization; `< H_eff(a, p)` for attack cost minimization).
- `domain`: `design` or `cryptanalysis`. It selects the worker's reference and participates in
  slot fairness (section 4.3).
- `relation`: `successor_of`, `tests_assumption`, `redesigns_after`, `instantiates_attack`,
  `related`.
- The descriptor is immutable. It is written in the message of the PR's first commit, which the
  gate reads (the PR body only displays it).

What used to be `expand`, `deepen` and `organize` is now a property of the target: a new route,
cheaper construction or redesign targets the primitive (or an existing root/inner node); closing an
obligation targets a leaf; attacking or tightening an attack targets an assumption (or an attack
leaf).

### 4.2 States

```
propose / sync ─→ planned ─next─→ running ─report─┬─ done        → summary note, PR ready → gate → merged | closed
                     ↑      │                     ├─ unresolved  → planned (resume: same task, same PR)
                     │      └─ invalidated /      ├─ blocked     → blocked (reason recorded)
                     │         dominated          └─ gate_failed → planned (retry with gate error, up to cap)
                     │         → cancelled
                     └───────── resume ───────────┘
```

`planned` tasks are local (no PR). The draft PR is opened by `next`. A `planned` task whose
submission becomes invalidated or dominated on `sync` transitions to `cancelled`. A merged or
closed task is never reopened; follow-up work is a new task (`successor_of`).

### 4.3 Continuous loop: automatic task generation, invalidation and fairness

`sigaba sync` computes `H_eff`, submission validity, `N*(G)` and `leaves(G)` from `main` and
`records`, and maintains a **self-replenishing backlog** so research continues across both design
and cryptanalysis without manual re-seeding.

**1. Attack → invalidation → redesign cascade (closed loop).**
Whenever a new `Proved` `attack` or `refute_premise` lowers `H_eff(a, p_id)`:

- Every submission `u` (proved or open) with a premise `(a, p_id, k)` where `k > H_eff(a, p_id)`
  becomes **Invalidated** (linked to the breaking attack).
- Every `planned` task whose target only serves invalidated submissions is marked `cancelled`;
  any locally `running` dispatch whose target only serves invalidated submissions is expired
  immediately (enforced by hook H4) so quota is not wasted on a dead branch.
- `N*(G)` is recomputed over only still-valid `Proved` submissions (reverting to the next-cheapest
  valid submission, or `∞` if none remains).
- If `N*(G)` increased or became `∞`, `sync` immediately enqueues a P1 **redesign** task
  (`relation: redesigns_after`) instructing Design AI to construct a new submission valid under the
  latest `H_eff` (by re-parameterizing `a`, switching to another assumption in `R`, or proposing a
  child goal over an extended registry `R'`).
- Whenever a `Proved` `attack_family` on `a` merges, `sync` enqueues a high-priority
  `cryptanalysis` task (`relation: instantiates_attack`) for each active premise `(a, p_id, k)`
  asking a worker to instantiate the family at `p_id` (producing a concrete `a.Attack p_id c`
  proof so `H_eff(a, p_id)` is lowered mechanically in Lean).

**2. Priority tiers for automatic task generation (`sync`).**
For every active goal `G` that has not reached its `threshold`, `sync` ensures a `planned` task
exists (unless one is already `planned`, `running`, or `stalled`) in this priority order:

| Priority | Trigger | Task created |
| --- | --- | --- |
| **P1: Redesign / initial construction** | `primitive` goal with `N*(G) = ∞` and no active (non-invalidated) open submission | `design` task targeting `(P, R)` to build a submission valid at current `H_eff` |
| **P2: Instantiate proved family attacks** | A `Proved` `attack_family` on `a` has not been checked against an active premise `(a, p_id, k)` | `cryptanalysis` task (`instantiates_attack`) to prove concrete `a.Attack p_id c` |
| **P3: Close open leaves** | Any leaf in `leaves(G)` (belonging to a non-invalidated, non-dominated submission or attack) | `design` or `cryptanalysis` task targeting that leaf |
| **P4: Attack active premises & minimize attack cost** | Any active premise `(a, p_id, k)` of a `primitive` goal, or any `assumption` goal with `H_eff(a, p_id) > threshold` (default `0`), with no active attack trying to beat `H_eff` | `cryptanalysis` task targeting `(a, p_id)` with `target_bound: H_eff(a, p_id)` (noting any premise `k` that breaks a live submission if `c < k`) |
| **P5: Minimize design cost** | `primitive` goal with `N*(G) < ∞` (and `threshold == null` or `N*(G) > threshold`) and no active candidate aiming below `N*(G)` | `design` task targeting `(P, R)` with `target_bound: N*(G)` to construct a valid submission with `u'.N < N*(G)` |

In addition, the orchestrator may add tasks explicitly via `propose --file F` (at most 6 per call);
the controller rejects a goal not on `main` or in an open PR, a target outside `Cone(G)`, a
concrete attack with `c ≥ H_eff`, and a duplicate of a planned or running task on the same target.
When a report adds a new definition tagged `assumption`, `sync` automatically registers a
`cryptanalysis` task (`tests_assumption`) on it. Follow-ups in reports remain suggestions for the
orchestrator.

**3. Design / cryptanalysis slot fairness.**
`sigaba next` picks the highest-priority planned task (FIFO within a tier), subject to one
fairness rule so neither loop starves the other: when both `design` and `cryptanalysis` have
planned tasks, and `max_parallel ≥ 2`, at least one running slot is reserved for each domain (when
`max_parallel == 1`, `next` alternates domains after each completed dispatch).

**4. Anti-spin and auto-stop (shared via GitHub).**
Because P4 and P5 are open-ended, `sync` tracks the timestamp of the last improvement per
`(goal, target, target_params)` (last drop of `N*(G)` or invalidation for P5; last drop of
`H_eff(a, p_id)` for P4), together with a compact digest of prior attempts and blockers from
**GitHub PR report comments (`sigaba-report-v1`) and merged summary notes** across all machines:

- Every retry's task block includes the digest of prior attempts at the current record so the next
  worker tries a different strategy instead of repeating a dead end.
- If **12 hours** elapse with no improvement on a target, `sync` automatically stops
  auto-enqueuing that target (`stalled`). Any change to the record (a cheaper submission proved, a
  stronger attack proved, or an invalidation) or an explicit orchestrator `propose` resets the
  12-hour timer immediately.
- When no active (non-stalled) targets remain, the continuous loop exits cleanly instead of
  spinning.

## 5. Dispatch and the continuous loop

`sigaba next` takes the highest-priority planned task (FIFO within a tier, respecting domain
fairness from section 4.3), refuses when paused or when the number of running dispatches reaches
`max_parallel` (default 3), opens the draft PR if needed, creates the worktree from the DAG's
latest `main` (`~/.sigaba/worktrees/<repo-key>/<uuid>`, branch `research/<uuid>`) and returns:

```json
{"dispatch": "d_4be1c2", "task": "<uuid>", "deadline": "2026-12-07T12:30:00Z",
 "spawn": {"provider": "codex", "tool": "spawn_agent",
           "args": {"task_name": "d_4be1c2", "agent_type": "sigaba-worker", "message": "Start."}}}
```

The orchestrator makes exactly that call. The hooks (section 8) check it, bind the new worker to
the dispatch and give the worker the canonical prompt. A dispatch is single-use and expires at its
deadline (default 30 minutes, `next --minutes`).

### 5.1 The canonical prompt and caching

Prompt caching works on identical prefixes, so the worker's context is laid out from most to least
shared:

1. **Role definition** (`sigaba-worker`), identical for every worker: the worker contract, the
   DAG rules, the domain references. It lives in the provider's agent-role mechanism (Claude Code
   `.claude/agents/sigaba-worker.md`; Codex agent role; Antigravity subagent type), so it is part of
   the system prompt.
2. **Start message**: the fixed text `Start.`.
3. **Injected context**, in this order:
   - the **goal block** (contract, current `N*(G)` and best submission breakdown, current `H_eff`
     table for active assumptions, invalidated submissions with breaking attacks, and the active
     tree with statuses, as of the last `sync`; identical for all dispatches of a goal between
     syncs), then
   - the **task block** (descriptor, target, `target_bound`, compact digest of prior attempts at
     the current record, worktree path, report path, deadline, dispatch ID).

No timestamps or IDs appear before the task block. The controller reads each worker's token usage
(including cache reads) from the transcript path that the stop hook receives and shows it in
`status`.

### 5.2 Continuous research loop (interactive mode)

Research does not end when one submission or one attack is proved. Inside the user's interactive
session (using the provider's own continuous loop or `/goal` mode, never a controller-spawned
model process), the orchestrator runs the loop:

1. Run `sigaba sync`: pulls `main`, `records` and open PRs; recomputes `H_eff`, invalidations and
   `N*(G)`; cancels obsolete tasks; generates new P1–P5 tasks; surfaces any ready PR whose gate
   failed.
2. Check stop conditions: exit cleanly if `sigaba pause` is set, if an optional session cap
   (`--max-dispatches` or `--max-hours`) has been reached, or if every active goal has met its
   `threshold` (none remain open-ended).
3. Optionally call `sigaba propose` to steer strategy (e.g., a specific algorithmic route or attack
   family) before dispatching.
4. Call `sigaba next` and spawn native worker subagents until `max_parallel` slots are filled or
   no dispatchable task remains.
5. Wait for either:
   - a running worker to finish (its stop hook runs `sigaba done <task>`, verifying files, pushing
     and marking the PR ready, and returns a short report to the orchestrator), or
   - if no tasks are dispatchable because pending work depends on open ready PRs currently in CI,
     run `sigaba wait-gate [--timeout M]` to wait until a PR merges or fails the gate.
6. Return to step 1.

**Long-horizon context hygiene.** Because an infinite loop spans many dispatches:
- All controller commands emit compact JSON (active frontier and diffs only; never raw Lean files
  or full build logs). Heavy reasoning stays inside disposable worker subagents.
- All durable state lives in the DAG repository (`main`, `records`, open PRs) and `~/.sigaba/state`.
  Compacting the orchestrator's conversation or starting a fresh interactive session resumes the
  loop immediately on the next `sigaba sync`.
- `sigaba pause` stops new dispatches cleanly while letting running workers finish; `sigaba pause
  --off` resumes.

### 5.3 Multi-machine coordination (GitHub as single source of truth)

Independent orchestrators on separate machines can work on the same DAG repository and goals
simultaneously with no central coordination server; GitHub (`main`, `records`, open PRs and their
comments) is the sole source of truth:

- **Shared loop state.** Because `H_eff`, submission invalidation, `N*(G)`, `Cone(G)` and
  dead-end histories and 12-hour auto-stop timers are all derived from `main`, `records`, PR
  reports and summary notes,
  an attack merged by Machine A automatically invalidates affected submissions and triggers P1
  redesign on Machine B on B's next `sync` (and a cheaper submission merged by Machine B lowers
  `N*(G)` for all other machines).
- **Open-PR leases and deduplication.** When `next` opens or resumes a draft PR, it records
  `active_until` (the dispatch deadline plus grace) in the PR's status header. On `sync`, every
  machine reads all open task PRs:
  - For **P2** (`instantiates_attack`) and **P3** (open leaves): a target with any open ready PR
    or any non-stale draft PR (`now < active_until`) is treated as claimed and is not duplicated.
  - **Stale takeover**: if a draft PR passes `active_until` with no update (e.g., its machine
    stopped or lost connectivity), other machines treat the target as unclaimed and may open a
    new task PR (`relation: successor_of`); a machine NEVER pushes to another machine's
    `research/<uuid>` branch (it may read partial files via `sigaba pr fetch`).
  - For **P1** (redesign), **P4** (attack search) and **P5** (cost reduction): parallel exploration
    of different approaches across machines is allowed; `sync` includes the `scope` of other
    machines' active open PRs in the goal/task block so workers choose distinct routes.
- **In-flight invalidation.** If Machine A merges a breaking attack while Machine B has a worker
  running on an invalidated submission, Machine B's `sync` immediately expires that local dispatch
  (hook H4 stops further work and lets it close out cleanly); even if it finishes before `sync`,
  gate rule R2 rejects the merge.
- **Optimistic concurrency and pending PRs.** If two machines call `next` on the same leaf in the
  same window, each uses its own `research/<uuid>` branch with no Git conflict; the first to merge
  closes the leaf and the superseded draft is closed on the other machine's next `sync`. Ready PRs
  currently running in CI do not alter official `H_eff` or `N*(G)` until merged (preserving the
  trust model), but `sync` surfaces them as advisory `pending_attacks` / `pending_submissions` in
  `status` and the goal block.

## 6. Workers and reports

A worker:

- works only in its worktree (Lean files under `dag/`) and its scratch directory;
- checks its files with `sigaba worker-verify` (precheck and `dag_verify` against the base; it
  also validates the report);
- never commits, pushes, runs `gh` or other controller commands;
- ends by writing `<worktree>/.sigaba/report.json`:

```json
{
  "outcome": "done | unresolved | blocked",
  "summary": "prose for the summary note: what was established (node names), what was attempted, exact blockers, next steps",
  "established": [{"claim": "…", "evidence": "verified | sketch | informal | heuristic | literature", "refs": ["prop:…"]}],
  "attempted": ["…"],
  "blockers": ["…"],
  "follow_ups": [{"target": "prop:…", "domain": "design", "title": "…", "scope": "…"}],
  "files": ["dag/Definitions/Def_….lean", "dag/Solutions/…/Sub_….lean"],
  "falsification": "attempted | not_applicable | skipped"
}
```

Falsification first, sources and honesty rules are as in v1.3 (`references/worker.md`).

When the worker stops, the stop hook runs `sigaba done <task>` (the orchestrator can also run it):

1. read and validate the report (an invalid or missing report counts as `unresolved` with the
   validation errors recorded);
2. verify the listed files byte for byte against the current `main`; commit exactly the files that
   pass; push;
3. post one PR comment with the report (a `sigaba-report-v1` block);
4. by outcome: `done` writes the summary note from `summary`, adds it, and marks the PR ready;
   `unresolved` returns the task to `planned`; `blocked` records the reason.

There are no periodic checkpoints. Progress of a running worker is visible locally (`status`).

## 7. The gate

The gate keeps every v1.3 check for the node kinds of section 2, and adds:

- **R1 Kinds of PR.** A PR that adds files under `dag/` is either a task PR (branch
  `research/<uuid>`, a valid descriptor in its first commit) or an administrative PR (opened by a
  maintainer listed in `meta/trusted.json`'s `maintainers` array; `dag_tools.py init` initializes
  `maintainers` with the repository owner, and existing DAGs populate `maintainers` in
  `meta/trusted.json` on `main`). Anything else fails.
- **R2 Target and bounds.** The descriptor's goal is on `main`; its target is in `Cone(G)` on
  `main`. In addition:
  - every new `submission` statement added by the PR MUST be valid at the current `H_eff` on `main`
    (no premise `(n, p_id, k)` may exceed `H_eff(n, p_id)`), and MUST match the goal's `(P, R)`.
    Backup submissions with `u'.N ≥ N*(G)` are permitted at the gate (the scheduler steers cost
    reduction below `N*(G)`);
  - every new concrete `attack` statement `a.Attack p c` added by the PR MUST satisfy
    `c < H_eff(a, p_id)` on `main` (strict improvement over the current effective strength).
- **R3 No orphan open propositions.** Every closed `Prop` definition the PR adds in
  `dag/Definitions/` is, after the merge, at least one of:
  1. in `Cone(G)` (reachable from the task's target — or from a new valid `submission` / `attack` /
     `attack_family` root for `G` added in the same PR — through solution hypotheses of the PR or
     of `main`),
  2. proved or refuted by a complete solution in the same PR, or
  3. referenced in the body of another declaration in the same PR (helper vocabulary).
  A proved lemma that nothing uses yet is allowed; an unproved, unreferenced closed `Prop` is not.
- **R4 Summary.** A task PR that is ready adds exactly one note `dag/Notes/task-<id8>-<slug>.md`
  (tag `research-summary`) whose block names its task.
- **R5 Goals.** A `statement` goal note has at least one root, and every root is a statement on
  `main` or in the same PR. A `primitive` goal names a `primitive` definition declaring `(P, R, as)`
  and an `assumption` goal names an `assumption` definition, on `main` or in the same PR.
- **R6 Structured metadata.** `dag_verify` records the extracted `submission`, `attack`,
  `attack_family` and `refute_premise` metadata (section 2.3) in `records`, from which `H_eff` and
  `N*(G)` are derived deterministically.

## 8. Enforcement

| Layer | Enforces | Bypassable? |
| --- | --- | --- |
| Gate (section 7) | what can be merged | no: it is the only way to `main` |
| Controller | the state machine; only `sync` and `propose` create tasks; `done` only for a running dispatch; report validation | by not using it, which the gate then refuses |
| Hooks (below) | canonical prompts, one worker per dispatch, no follow-ups, deadlines, worker scope | guard rails only; the gate still decides |

### 8.1 Hook rules

- **H1 Spawn.** A subagent spawn from a session is allowed only with role `sigaba-worker` and a
  live, unused dispatch ID in the field below; at most one spawn per session may be pending (not yet
  bound). Other subagent spawns in a session that holds running dispatches are allowed only with
  roles other than `sigaba-worker` and do not get worker permissions.
- **H2 Injection.** The hook replaces or adds the canonical prompt (section 5.1).
- **H3 Binding.** The new worker's ID is bound to the dispatch; the dispatch becomes used.
- **H4 Worker scope.** Tool calls of a bound worker may write only in its worktree and scratch
  directory; Git writes, `gh`, and controller commands other than `worker-verify` are refused;
  after the deadline (or early expiration by `sync` upon submission invalidation) only writing the
  report is allowed (for `grace`, default 5 minutes); after the report, every call is refused.
- **H5 Orchestrator.** Follow-up messages to a bound worker are refused. Pushes, `gh` writes and
  GitHub API writes on the DAG and on task branches are refused (an extension of
  `templates/dag/tools/dag_guard.py`), as are edits of `~/.sigaba/state` and of hook
  configuration.
- **H6 Stop.** When a bound worker stops, the hook runs `sigaba done`.

Hooks fail closed: on an internal error they answer with an explicit deny (Antigravity treats a
crashed hook as allow, so this MUST be handled in the hook itself).

### 8.2 Per provider (verified on 2026-12-07)

Verified with headless test runs: Claude Code (current), Codex CLI 0.172.0, Antigravity CLI
(`agy`, current).

| | Claude Code | Codex | Antigravity |
| --- | --- | --- | --- |
| Spawn tool seen by `PreToolUse` | `Agent` (`prompt`, `description`, `subagent_type` in plain text) | `collaborationspawn_agent` (`task_name` plain; `message` **encrypted**) | `invoke_subagent` (`Prompt`, `Role`, `TypeName` in plain text) |
| H1 field carrying the dispatch ID | `description` | `task_name` | `Role` |
| H2 injection | `updatedInput` replaces `prompt` ✔ | `SubagentStart` → `additionalContext` ✔ (rewriting `message` breaks the subagent: it must stay encrypted) | `overwrite` replaces `Prompt` ✔ |
| H3 worker ID | `SubagentStart.agent_id`; worker tool calls carry `agent_id` ✔ | `SubagentStart.agent_id`; worker tool calls carry `agent_id` ✔ | worker tool calls carry their own `conversationId` and the orchestrator's `rootConversationId` ✔ |
| H5 follow-up tool, deny | `SendMessage` ✔ | `collaborationfollowup_task` (also `send_message`, `send_input`) ✔ | `send_message` ✔ |
| H6 stop event | `SubagentStop` (`agent_transcript_path`) | `SubagentStop` (`agent_transcript_path`) | `Stop` with the worker's `conversationId` |
| Hook trust | settings or plugin | one-time approval in `/hooks` per `CODEX_HOME` (Orca keeps one per account) | `.agents/hooks.json` or `~/.gemini/config/hooks.json`; no approval |

Observed caveat: with Claude Code, context added at `SubagentStart` was treated as secondary to
the spawn prompt; replacing the prompt (`updatedInput`) works as intended, so H2 uses it.

What the hooks cannot guarantee: in Codex the start message is unreadable, so an orchestrator could
put contrary instructions there. The worker can then still act only within its task's worktree,
and only verified files reach the PR, which the gate checks.

### 8.3 Installation

`sigaba hooks install` writes the hooks for the providers it finds, at user level, and prints
what the user must approve (Codex `/hooks`). The hooks do nothing in sessions that have never run
`sigaba next`. The plugin ships the same hooks where the provider's plugin format supports them.

## 9. Commands

```
sigaba doctor                      checks git, gh, permissions, the core build, hooks
sigaba sync                        fetches main, records and PRs; updates H_eff, invalidations, N*(G); refills P1–P5 tasks
sigaba goals | goals show FP       goals, best valid cost N*(G), H_eff, invalidated submissions, trees, tasks per node
sigaba goal prepare|review|register
sigaba propose --file F            planned tasks (explicit steering; sync also refills P1–P5)
sigaba next [--minutes M]          dispatch: PR, worktree, spawn call (with domain fairness)
sigaba done TASK                   ingest a report (normally run by the stop hook)
sigaba resume TASK                 a blocked or unresolved task back to planned
sigaba status                      running dispatches, planned/stalled tasks, N*(G), H_eff, usage, cache hits
sigaba wait-gate [--timeout M]     wait for an open ready PR to merge or fail the gate
sigaba pause [--off]               pause or resume new dispatches cleanly
sigaba stop [TASK]                 expire running dispatches
sigaba worker-verify               the worker's check (also validates the report)
sigaba pr fetch --task ID --pr N   another PR's files, pinned, for reading or a local build
sigaba hooks install | hook EVENT  hook installation / entry point
sigaba gc                          storage cleanup (as in v1.3)
```

## 10. Removed from v1.3

Episodes, runs and run budgets; the watchdog and periodic checkpoints; the status comment; the six
`(domain, operation)` queues and `operation`; plans, candidates and the research graph; the
supervised mode (`run start --backend`); `task create`, `task checkpoint`, `artifact propose`,
`progress record`, `task finalize` as separate steps; `depends_on` (a task cannot be ready until its
imports are on `main`, which the gate checks); the goal-result cache; theorem nodes with `sorry`.
Schemas: `goal`, `task`, `report`, `summary` remain; `plan`, `candidate`, `checkpoint`,
`progress` go.

## 11. Migration of the existing DAG

One maintainer PR, after the code for v2 is merged:

1. Each `dag/Theorems/Thm_<slug>.lean` (`theorem N (a : A) … : P := by sorry`) becomes
   `dag/Definitions/Def_<slug>.lean` with `def N : Prop := ∀ (a : A) …, P`.
2. Each solution becomes `theorem solution : H₁ → … → Hₙ → N`, where `Hᵢ` are the propositions its
   v1.3 proof used (from the records' `uses`); the old proof is wrapped with `intro` of the
   hypotheses and the old constant names bound to them. Proofs that fail after the mechanical
   rewrite are fixed by hand or listed in the PR.
3. Definitions and notes are kept; `refs: [theorem:…]` become `prop:…`.
4. The existing goal note is replaced by a v2 goal (`primitive`, `assumption`, or `statement`).
5. The `records` branch starts over: every node is verified in a new environment, and
   `#sigaba_neo_platform_inspect` populates submission/attack metadata to derive `H_eff` and `N*(G)`.

Task summary notes keep their text; their `sigaba-summary-v1` blocks are left as historical data.

## 12. Open questions

1. Codex agent roles: the exact mechanism for the `sigaba-worker` role definition and whether
   `agent_type` can be restricted at spawn (to verify during implementation).
2. The orphan rule R3 needs the statuses of the PR's own solutions at gate time; the gate already
   computes them per PR.

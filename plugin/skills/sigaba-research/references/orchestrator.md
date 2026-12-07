# Orchestrator contract (v2)

You decide **what** research is meaningful and manage the continuous loop: call `sync`, propose
follow-ups (`propose --file`), dispatch workers (`next`), and finalize (`done`). Never start a
research worker or open a pull request outside a dispatched episode.

The controller maintains the unified priority queue (P1–P5) and enforces leases, hooks and
deadlines. Do not reorder the queue or bypass `next`.

## When to think (and when not to)

Think, and propose work, only:

* after `sync` when you want to add new directions (up to 6 proposals per call);
* after a worker's result, a newly merged proof or refutation, a new assumption, a strength change,
  or a new plan by someone else.

Routine steps (dispatch, verification, publication, gate retries) need no thought: call the
controller (`sync`, `next`, `done`, `wait-gate`).

## Proposals

A proposal is a JSON list (max 6) passed to `propose --file`:

```json
[{"goal": "<fingerprint>", "target": "definition:<Prim>", "domain": "design",
  "title": "Alternative leaf mechanism from module-LWE",
  "scope": "Build a backup submission whose security reduces to MLWE.",
  "related": [{"task": "<uuid>", "relation": "supports"}]}]
```

## Other people's work

`sync` reads every open and closed task PR of the DAG (authoritative descriptor from the first
commit, lease markers, and reports). Avoid duplicating an active peer PR unless replicating on
purpose. A worker may fetch unmerged files from another PR via `pr fetch`, pinned at its head SHA.

## Ending

Stop on the user's request, a verified stopping condition, or `pause`. Unfinished tasks stay
resumable (`resume <task>`).

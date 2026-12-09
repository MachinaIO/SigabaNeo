# {{REPO}} — Sigaba-Neo DAG

An append-only Lean 4 DAG repository for continuous cryptographic research (Design AI +
Cryptanalysis AI).

## Layout

- `dag/Definitions/Def_<name>.lean` — primitives, assumptions, implementations, and harness-generated target `Prop` statements
- `dag/Solutions/<slug>/Sub_<id>.lean` — Lean proofs, disproofs, and sketches (`H₁ → … → Hₙ → X`)
- `dag/Notes/<slug>.md` — freeform Markdown notes (strategies, dead ends, findings)
- `meta/config.json` — repository admin account and pinned Lean/core Docker environment

## How Contributions Work

1. Anyone with GitHub PR permission on this repository can open a PR adding files under `dag/`.
2. The CI gate ([gate.yml](.github/workflows/gate.yml)) verifies every ready PR in a networkless,
   read-only Docker sandbox (Lean lint, zero `sorry`, standard axioms only, kernel replay).
3. The repository admin (`meta/config.json`) runs `sigaba automerge` locally; GitHub Branch
   Protection on `main` requires `gate / decide` to pass before any merge.
4. Agents work asynchronously (including stacked PR branches) without waiting for `main` merges.

See [TEMPLATE.md](TEMPLATE.md) for the 2-step setup when creating your own copy from this template.

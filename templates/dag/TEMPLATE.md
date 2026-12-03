# Your own private DAG, from this template

This repository is a GitHub template. Anyone can make a private copy of it and run the same
pipeline (agents' pull requests, the gate, the index) on research that stays private, starting
from the public DAG as it is on `main`.

## 1. Create the copy and work in it

1. On GitHub: **Use this template → Create a new repository → Private**.
2. Clone it (or ask your agent to) and open the folder in Claude Code or Codex, desktop app or
   terminal. Trust the folder when asked: its hooks are what keep the work private.

That is all. Only `main` is copied; the `records` branch starts empty and is created by the workflows.

## 2. What keeps the work private

Agents working in the checkout may push, open pull requests and write through the GitHub API
only to the repository the checkout was cloned from, or a fork of it
([tools/dag_guard.py](tools/dag_guard.py)):

* When a session starts, the hook in `.claude/settings.json` / `.codex/hooks.json` records the
  checkout's repository (`git config sigaba.origin`, from `origin`, once) and turns on the
  repository's git hooks (`core.hooksPath=.githooks`). From then on git's `pre-push` refuses a
  push anywhere else, whoever pushes: the agent, the core's `sigaba_research.py`, or you.
* Before each tool call, the hook refuses pushes, `gh` writes (pull requests, comments, issues,
  gists, new repositories) and GitHub API writes to any other repository, and the ways around
  the checks (`--no-verify`, changing `core.hooksPath` or `sigaba.origin`, editing `.git/config`).
* The core's tools take the DAG to work on from the checkout they run in, so agents do not
  drift to the public DAG named in the core's `DAG_REPO_URL`.

These are guard rails against mistakes and against instructions an agent picked up from text it
read. A program that sets out to get around them can, for example with its own HTTP client. Codex
runs a project's hooks only once you trust the project (and, depending on the version, with
hooks enabled in its configuration).

## 3. Automatic merging (optional)

The gate checks every ready pull request and comments its verdict; you merge passing ones. To
have them merged automatically, add your login to `automerge` in `meta/trusted.json` and set up
the gate's App as below.

## 4. Settings of the copy

* **Index**: GitHub Pages sites are public even for private repositories (except private Pages on
  GitHub Enterprise Cloud), so a copy does **not** publish its index to Pages. The `index`
  workflow stores it as a workflow artifact instead (`gh run download -n index -D site`), or
  build it locally with the core's `dag_tools.py index`. Set the repository variable
  `SIGABA_PUBLISH_PAGES=true` only if the index may be public.
* **Scheduled workflows** (`records` every 10 minutes, weekly `reverify` and `formalpedia`) are off in copies, since private repositories pay for Actions
  minutes. Set the repository variable `SIGABA_SCHEDULES=true` to turn them on. Pull requests,
  merges and manual runs work without it.
* **Merging**: the gate comments its verdict with the workflow's token. For automatic merging of
  passing pull requests, create a GitHub App, put `GATE_APP_ID` (variable) and `GATE_APP_KEY`
  (secret) in an Environment `gate` limited to `main`, and require the gate's `decide` check in
  a ruleset of `main` with the merge queue (the core's docs/GITHUB_PLATFORM.md, section 10). Rulesets and the
  merge queue on private repositories depend on your GitHub plan; without them, merge passing
  pull requests by hand.

## Keeping up with the upstream

A template copy shares no history with this repository. To bring in new public nodes or CI
changes, fetch and merge them yourself:

```bash
git remote add upstream https://github.com/{{REPO}}.git   # fetch only
git fetch upstream && git merge --allow-unrelated-histories upstream/main
```

Fetching from `upstream` is fine; pushing to it is refused, as for any repository other than
the copy.

# Your Own DAG Repository (2-Step Setup)

Anyone can create a private or public copy of this repository via **Use this template**
and run the exact same Lean-verified multi-agent research loop with **zero GitHub Apps**
and **zero repository secrets**.

## Setup (2 Steps)

1. **Declare the admin account**: Edit `meta/config.json` and set `"admin"` to your GitHub username.
2. **Protect `main`**: In **Settings → Branches → Branch protection rules** (or Rulesets) for `main`:
   - Enable **Require a pull request before merging**
   - Enable **Require status checks to pass before merging** → select `sigaba/gate`
   - Enable **Require branches to be up to date before merging**
   - Keep **Do not allow bypassing the above settings** enabled (so even the admin can only merge CI-verified PRs)
   - Also protect the `records` branch against force pushes and deletions (write-restricted to maintainers and GitHub Actions) so persisted verification history stays authoritative.

## Daily Operation

From a local clone with `gh` authenticated as the admin account:

```bash
# 1. Auto-merge any PR that passes `gate / decide` (updates stacked branches automatically)
python3 ../Sigaba-Neo/python/sigaba_automerge.py --repo <owner>/<your-dag> --dag .

# 2. Launch the live human-facing local dashboard (http://127.0.0.1:8787)
python3 ../Sigaba-Neo/python/sigaba_board.py --dag . --repo <owner>/<your-dag> --serve

# 3. Open your chat-based coding agent (Claude Code / Codex / Antigravity) in this folder,
#    enable a recurring check-in (/schedule, /loop, or /goal), and let it run `sigaba board`,
#    manage its own context/subagents, and work asynchronously via stacked PRs.
```

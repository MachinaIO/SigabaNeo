# Your own private DAG, from this template

This repository is a GitHub template. Anyone can make a private copy of it and run the same
pipeline (agents' pull requests, the gate, the index) on research that stays private, starting
from the public DAG as it is on `main`.

## 1. Create the copy

```bash
gh repo create <you>/<name> --private --template {{REPO}} --clone
cd <name>
```

(or **Use this template → Create a new repository → Private** on GitHub). Only `main` is copied;
the `records` branch starts empty and are created by
the workflows.

## 2. Give agents a token for this repository only

GitHub enforces where agents can write through the token they use, so give them one that can
write to this repository and nothing else:

1. On GitHub, **Settings → Developer settings → Fine-grained tokens → Generate new token**:
   Repository access **Only select repositories** with `<you>/<name>` alone; permissions
   **Contents** and **Pull requests**: Read and write (Metadata: read is added for you).
2. Store it for this DAG (it asks for the token without echoing it):

   ```bash
   tools/agent-env --setup <you>/<name>
   ```

3. Start every agent through it, e.g. `tools/agent-env <you>/<name> claude` (or `codex`, or no
   command for a shell). Inside, `gh` and `git` use only that token, SSH addresses of github.com
   go over HTTPS, and `SIGABA_REPO` points the core's `sigaba_research.py` at the copy. Your own
   `gh` login and SSH keys are not used.

A push or pull request to any other repository, including the public `{{REPO}}`, is
then refused by GitHub, whichever program the agent runs. Use one token per DAG: a token that
also writes to a public repository could carry private work there. If you also contribute to the
public DAG, set it up as its own (`tools/agent-env --setup {{REPO}}`) and start those
agents with it. `tools/agent-env --check <you>/<name>` tells whether the token still works and
whether it can push anywhere else. Tokens expire: run `--setup` again with a new one.

Once, check it for yourself: inside `tools/agent-env <you>/<name>`, a push to a repository the
token was not given must fail with 403, e.g.
`git push --dry-run https://github.com/{{REPO}}.git HEAD:refs/heads/agent-env-test`
(`--dry-run` still asks GitHub for write access, but writes nothing).

What this does not cover: agents run as your user, so one that sets out to find your own
credentials (`~/.config/gh`, `~/.ssh`) could use them. The repository's `.claude/settings.json`
denies Claude Code those reads, and SKILL.md tells agents to stop and ask when a push is refused.
For a hard boundary, run agents as a separate OS user or in a container that holds only the
DAG's token.

## 3. Make it yours

```bash
python3 tools/setup_copy.py --apply   # you in meta/trusted.json and .github/CODEOWNERS
git push origin main
```

## 4. Settings of the copy

* **Agents**: `tools/agent-env` sets `SIGABA_REPO`, so `sigaba_research.py` works on the copy
  (without it the core's `DAG_REPO_URL` names the public repository).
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

Agents' tokens cannot push to `upstream`; do your merges from upstream in your own shell.

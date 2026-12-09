@AGENTS.md

# Antigravity (`agy`) Command-Shape Rule

In `agy`, compound shell constructs (`&&`, `;`, `|`, `for`, `$(...)`, `$VAR`, `{...}`, `xargs`,
`2>/dev/null`) disable binary/subcommand prefix matching and force a brand-new exact-string
approval prompt on every invocation (especially when `BypassSandbox: true` is used).

Follow these rules in every session:

1. **Keep non-network commands inside the sandbox (`BypassSandbox: false`)**:
   - Never set `BypassSandbox: true` for local file inspection, `ls`, `cat`, `find`, `rm`, `git add/commit/status/diff`, or local `python3` / `lake` scripts.
   - Only use `BypassSandbox: true` for the single standalone command that genuinely requires network access (e.g. `gh`, `git push`, `git fetch`).
2. **Always run `gh`, `git`, and `sigaba` as single standalone commands**:
   - Start the command directly with `gh`, `git`, or `sigaba` — never chain with `&&`, `;`, `|`, or `for` loops (e.g. no `gh ... | head`, no `git add && git commit`, no `for p in ...; do gh ...`).
   - Never use `{...}` (e.g. `--jq '{url, state}'`), `$VAR`, `$(...)`, or `xargs` in commands that require approval; omit `--jq` or use a simple dot path like `--jq .login` and parse output in a separate sandboxed step if needed.
3. **Avoid per-UUID / exact-path one-off commands outside the sandbox**:
   - Do not run repeated `BypassSandbox: true` commands with unique worktree/task UUID paths (`cat $(ls -t .../tasks/<uuid>/...)`, `rm -rf .../<uuid>/...`, `python3 ... --dir .../<uuid>`); use `read_file` or a sandboxed command instead.
   - To inspect SigabaPark PRs and standings, run `sigaba board` instead of looping `gh pr view` across individual PR numbers.

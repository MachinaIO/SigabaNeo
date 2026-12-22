# sigaba-neo

The optional plugin contains [one documentation skill](skills/sigaba/SKILL.md) for
SigabaNeo 0.9.0 and Lean `leanprover/lean4:v4.36.0-rc2`. It explains installation, problem
authoring, Lean declarations, library reuse and verification. It supplies no executable,
private Core installation or background service.

## Use the instructions directly

Open [SKILL.md](skills/sigaba/SKILL.md) as Markdown or copy the entire `skills/sigaba/`
directory into a skill search directory. Keep its five relative references together.
No client is required. Install the independent CLI from the selected Core checkout
using [Installation](skills/sigaba/references/installation.md). A Lake dependency
provides the library. The CLI is `bin/sigaba` in that checkout.

## Optional local plugin installation

Use a trusted checkout containing this version. Set `CORE` to its absolute path, for
example with `CORE=$(pwd -P)` in the repository root. Choose the relevant client.
These commands register a local package in that client's configuration. They do not
install Lean or select a Core for the verifier.

### Claude Code

```sh
claude plugin marketplace add "$CORE"
claude plugin install sigaba-neo@sigaba-neo
claude plugin details sigaba-neo@sigaba-neo
```

### Codex

```sh
codex plugin marketplace add "$CORE"
codex plugin add sigaba-neo@sigaba-neo
codex plugin list --marketplace sigaba-neo
```

### Antigravity

```sh
agy plugin validate "$CORE/plugin" --strict
agy plugin install "$CORE/plugin"
agy plugin list
```

All three distributions read `skills/sigaba/SKILL.md`. Some clients display the qualified
name `sigaba-neo:sigaba`. After refreshing the client's skill list, an example request is
“Explain this submission's verification report.” The Lean and verification commands
also work with the plugin absent.

## Upgrading

Before replacing an older installation, record the previous Core revision and keep
the old checkout and local state. Disable obsolete plugin copies and profiles through
the client's own controls. Put the chosen Core's `bin` first on `PATH`. Use `type -a sigaba`
and `sigaba doctor --json` to confirm the selected path and revision. The previous
launcher, bundled installation and three separate skills have been retired. There is
no plugin-managed upgrade or cleanup routine.

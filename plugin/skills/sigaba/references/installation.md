# Install the library and verifier

These examples use the SigabaNeo 0.9.0 CLI and `leanprover/lean4:v4.36.0-rc2`.
Use a trusted Core checkout at the exact revision chosen for the project. Read its
`lean-toolchain` and `lake-manifest.json`. Use Linux, Python 3.10+, Git, Elan and Bubblewrap
with user namespaces. Ordinary Lake configuration and Lean code can execute programs.
Only run ordinary builds on sources you trust.

## Provision the selected checkout

From its root, run the following once. This step may download dependencies.

```sh
CORE=$(pwd -P)
elan toolchain install "$(cat lean-toolchain)"
lake build
export PATH="$CORE/bin:$PATH"
command -v sigaba
sigaba version
sigaba doctor --json
```

Check that `doctor` reports the intended Core path, revision, toolchain and isolation.
Keep the built checkout in place. Its `bin/sigaba` also works by absolute path. Adding a
Lake dependency and configuring the command on `PATH` are separate steps.

## Try a new project offline

Keep `CORE` and `PATH` from above. This example helper copies an ordinary Lake project,
selects the local Core by path and reuses the provisioned package pins.

```sh
work=$(mktemp -d)
python3 "$CORE/tests/prepare_example.py" "$work/ExampleProject"
cd "$work/ExampleProject"
lake build
```

See [Verification](verification.md) for both checks. The helper is only for the example.

## Use an existing project

Align the project's `lean-toolchain` with Core. For a published revision, the following
prints a dependency block pinned to the selected checkout. Check that the commit is
available from the indicated repository before adding the block to `lakefile.toml`.

```sh
printf '[[require]]\nname = "SigabaNeo"\ngit = "https://github.com/MachinaIO/Sigaba-Neo.git"\nrev = "%s"\n' \
  "$(git -C "$CORE" rev-parse HEAD)"
```

For a local or unpublished revision, use the following block instead. The command quotes
the path even if it contains spaces.

```sh
python3 -c 'import json, sys; print("[[require]]\nname = \"SigabaNeo\"\npath =", json.dumps(sys.argv[1]))' "$CORE"
```

In a trusted project, resolve the dependencies with `lake update`, review the lock, and
run `lake build`. Use a single Lake configuration, either TOML or Lean. A Git pin requires
matching clean library sources in the verifier checkout. A path must resolve to that
checkout. Keep the toolchain, locked packages and compiled imports available. Set
`ELAN_HOME` to the provisioned Elan location if using a fresh home.

Verification is offline. A missing package, a mismatched pin or missing isolation gives
exit 2. Fix provisioning before retrying. A successful development build alone supplies
no independent verdict.

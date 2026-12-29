# Move to an ordinary Lean project

The 0.9.0 CLI checks named submissions. Each project owns its Lean files and notes.
The shared node format, automatic sketch assembly, GitHub gate and bundled research
controller have been retired. No live repository needs to be converted in place.

## Select the tools

Record the old repository revision, working tree changes, Lean toolchain, Core pin,
dependency lock and launcher path. Keep the old checkout, environment and unpublished
work intact. Use a separate directory for the new project and a trusted checkout of the
new Core. In that Core checkout, install the CLI independently of the plugin.

```sh
CORE=$(pwd -P)
elan toolchain install "$(cat lean-toolchain)"
lake build
export PATH="$CORE/bin:$PATH"
hash -r
type -a sigaba
sigaba version
sigaba doctor --json
```

Use Linux, Python 3.10+, Git, Elan and Bubblewrap with user namespaces. Compare the
reported path and revision with the chosen Core. If an alias, a previous plugin script
or `~/.sigaba/bin/sigaba` still wins, call `"$CORE/bin/sigaba"` directly and check your
shell's command configuration. Remove obsolete hook registrations and launch settings
through their owning client when ready. Disable stale copies of the three previous
skills before installing the [optional single skill](../plugin/README.md). No new
command cleans up `~/.sigaba`, stops existing processes, deletes worktrees or changes
repository settings.

## Replace entry points

| Previous entry point | Replacement |
| --- | --- |
| DAG diff verification, including `sigaba verify --dag … --new … --out …` | Verify the declaring module and theorem with `sigaba verify --project DIR --module M --theorem U --json`. Supply `--against FILE` for a reviewed problem. |
| `sigaba-problem-author` | Open [problem authoring](../plugin/skills/sigaba/references/problem-authoring.md) in the single `sigaba` skill. |
| `sigaba-research`, `sigaba-dag` | Use the [single skill](../plugin/skills/sigaba/SKILL.md) for library and verification instructions. There is no replacement research loop. |
| `sigaba orchestrator`, `board`, `automerge` | Removed. Any coordination, reporting and Git automation are the caller's choice. |
| Plugin-managed Core and `skills sync` | Install the CLI independently and distribute the canonical skill directory directly. |
| Worker updates, session hooks, provider startup, board server and polling | Removed. Old dispatch commands fail with exit 2. No worker or service is launched. |
| `sigaba_neo.py submit`, `check`, `dev`, downloads, card selection, `p2m_apply%` and node records | Use normal imports, named lemmas, explicit applications and your project's own source history. |
| `statement submission --import M --theorem U --check` | Still supported for one declaring import. Use `--project DIR` for an external package. Source generation without `--check` retains `--name`, `--out` and multiple imports. |

The old Python CLI filename forwards to the new CLI for compatibility. It cannot
restore old behavior. An old diff request is an error even in a valid Lake project.
The old generic claim format remains private to regression fixtures.

## Port one result

1. Identify the selected theorem and the exact definitions, complete proofs, assumptions,
   parameters and implementation circuit it needs. Retain the original revision and review record.
2. Create a separate Lake project. Align the toolchain and add the matching Core
   dependency as in [Installation](VERIFICATION.md#install-the-library-and-cli).
   Transfer only that closure. Keep specification modules independent of the solution.
3. Replace generated imports with ordinary module paths. Give repeated `solution`
   declarations meaningful names in namespaces. Preserve each original proposition
   and supply explicit arguments where a proof depends on another result.
4. Copy relevant Markdown notes as ordinary files. A recorded acceptance or sketch
   is historical information. It supplies no Lean term and no new verdict.
5. Build and independently check each closed submission. Compare the approved
   problem identity, actual theorem type, oracle choices, premise schedule and the
   costs computed from the implementation circuit ([CIRCUIT.md](CIRCUIT.md)) with the original. Record unresolved differences. Do not weaken a requirement
   to make the port compile.
6. If several projects need one stable definition, consider a separate reviewed
   library change in Std or another Lake dependency. Keep imports acyclic and keep
   project-specific experiments local.

## Worked migration

The [synthetic port](../tests/integration/Migration.lean) uses the example's original
data. In separate older environments two declarations both had the name `solution`.
The new module gives them different names without changing their types.

| Old proposition | New Lean name | Proof |
| --- | --- | --- |
| `A`, shorthand for `Spec Fixed Fixed.registry EchoIdentity.data` | `Requirements.established` | `EchoIdentity.1` |
| `B`, shorthand for `EchoIdentity.data.Valid (Registry.initial Fixed.assumptions)` | `Eligibility.initial` | `EchoIdentity.2` |

`pending : A → B → pending.target` still needs both arguments. The fully applied proof
is `pending Requirements.established Eligibility.initial`. The file uses actual
submission constructors and the trusted goal, and checks equality of the migrated
data and target to the originals by `rfl`. In ordinary new code `sigaba submission`
generates the data and target for you.

Try this in a new directory after the CLI setup above. Use the untouched specification
for review before adding the migrated Lean module.

```sh
work=$(mktemp -d)
python3 "$CORE/tests/prepare_example.py" "$work/project"
cd "$work/project"
sigaba statement snapshot --module ExampleProject.Fixed --problem ExampleProject.Fixed \
  --out "$work/problem.json" --json
cp "$CORE/tests/integration/Migration.lean" ExampleProject/Migration.lean
lake build ExampleProject.Migration
sigaba verify --module ExampleProject.Migration --theorem ExampleProject.Migration.complete \
  --against "$work/problem.json" --json
```

After the example reference is reviewed, the completed result verifies with
`scope = approved_problem`. The following negative control compiles in the same file
and must return exit 1 in the `binding` phase.

```sh
sigaba verify --module ExampleProject.Migration --theorem ExampleProject.Migration.pending \
  --against "$work/problem.json" --json
```

[The regression](../python/tests/test_migration.py) also compiles the two originals
separately, checks that the notes survive and confirms that the original files remain
unchanged.

## Rollback

Return to the saved checkout with its original Core pin, lock and toolchain. Restore
the previous command path or client selection explicitly. Keep the new work in its
separate directory until it is reviewed. No branch deletion, repository archival,
branch-protection change or history rewrite is required.

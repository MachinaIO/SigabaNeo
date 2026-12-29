# NanoClimb for Sigaba submissions

Use [init.py](init.py) once for a local Lake project and a
[provisioned Linux verifier](../../docs/VERIFICATION.md). Use NanoClimb itself
for workers, sessions, budgets and status. The adapter was tested with
NanoClimb 0.4.0. Install `nanoclimb` on PATH or set `NANOCLIMB_BIN` to its path.

## Initialize without model calls

Run from the repository root. This example uses a teaching problem with
trivial requirements and a circuit that repeatedly selects between two copies of the same byte.

```sh
work=$(mktemp -d)
python3 -B tests/prepare_example.py "$work/project"
cp experiments/nanoclimb/EchoCopy.lean "$work/project/ExampleProject/"
python3 -B python/check_layout.py --project "$work/project"
run="$work/run"
python3 -B experiments/nanoclimb/init.py "$run" --project "$work/project" \
  --submission ExampleProject.EchoCopy --problem ExampleProject.Fixed \
  --order Echo,gateKinds --kappa 128
ncbin=${NANOCLIMB_BIN:-nanoclimb}
"$ncbin" eval --cd "$run"
```

Choose a fresh run directory. Use `--module` if the theorem and its declaring
module have different names. Three arguments fix the objective for the run.

- `--problem` names the fully qualified DSL problem.
- `--order` lists algorithm names in decreasing priority, separated by commas.
- `--kappa` gives a positive integer at which to evaluate the cost functions.

Both [fixed circuits](../../docs/FIXED.md) and
[registry submissions](../../docs/CIRCUIT.md) use the physical NAND counts
of the submitted circuits. Each call to a named subcircuit contributes its
expanded work. The optional `gateKinds` metric is one if any algorithm
uses NAND and zero otherwise. Specify it last if desired.

```sh
bin/sigaba circuit cost --module MODULE --submission THEOREM --kappa N --json > nand.json
bin/sigaba circuit score nand.json --order Echo,gateKinds
```

At κ = 128 the example has 129 selectors at 32 NAND gates each.
Removing the loop changes the vector from `[4128, 1]` to `[32, 1]`.
Replacing the redundant selector by wiring gives `[0, 0]`.

The CLI and the judge select the same integer vector. The evaluator compares
it lexicographically, smaller first. NanoClimb receives numerical labels for
this ordering. Labels are comparable only within one run. Use the exact
vectors in `nanoclimb-eval` output for arithmetic. Start a new run after a
change of problem, index, order or evaluator. The judge rejects failed
evaluations and reports in a different unit. The separate
[`--steps` analysis](../../docs/CIRCUIT.md#exact-work-functions) is available
for studying source programs and reductions.

By default, the submission module and its imported submodules are editable.
Repeat `--keep path/to/File.lean` to select specific project-relative files in
the resolved closure. The problem module and its dependencies stay fixed.
Use `--brief FILE` for additional instructions. Review staged sources and the
brief before sending them to a worker provider.

## Run and inspect

Set `WORKER` to a NanoClimb-compatible executable and `MODEL` to a supported
model. Only the first command below starts workers.

```sh
"$ncbin" run --cd "$run" --no-apply --nc "$WORKER" --model "$MODEL" \
  --workers 2 --legs 2 --leg-timeout 5400
"$ncbin" status --cd "$run"
"$ncbin" eval --cd "$run" --best
diff -u "$run/ExampleProject/EchoCopy.lean" \
  "$run/.nanoclimb/best/ExampleProject/EchoCopy.lean"
```

`--workers` limits concurrent workers and `--legs` limits leg starts. For
multiple turns, keep refereeing enabled and use a worker that reports tool
calls and a session ID and supports `--resume`. NanoClimb 0.4.0 disables
continuation with `--no-referee`. See `nanoclimb --help` for budget options.

## Cache and verification

The workspace contains the Lean import closure of one local package.
NanoClimb keeps its own snapshots and history in `.nanoclimb/`.
`.nanoclimb/sigaba/` holds a single baseline library, the task and initial
measurement in `task.json`, and the score registry in `ranks.sqlite3`.
Keep the workspace and checkout in place. Start a fresh run to change the
objective, package, import graph or evaluator.

The registry assigns an immutable floating-point label between the nearest
observed vectors under a SQLite write transaction. This preserves one-step
differences even above 2⁵³. If no label fits NanoClimb's comparison tolerance,
the evaluation fails explicitly. Keep the registry with the run.

The judge hashes staged sources and reuses unchanged compiler outputs.
Edited sources and their importers compile in a private tree under NanoClimb's
temporary directory. NanoClimb removes that directory after evaluation,
including on timeout. `--jobs` limits compiler processes per evaluation and
`--eval-timeout` sets the time limit in seconds. The worker executable has
its own permissions outside the Lean sandbox.

A score is a search signal. For a proof verdict, apply the files from
`.nanoclimb/best/` to a copy of the original project and run
[`sigaba verify`](../../docs/VERIFICATION.md) there. Supply `--against`
for a reviewed problem snapshot and `--ledger` when required.

## Offline tests

```sh
python3 -B -m unittest -v python.tests.test_nanoclimb python.tests.test_exact_score
```

With `NANOCLIMB_BIN` set, the test also runs a local two-turn mock worker
through the actual runner and Lean evaluator without provider credentials,
then runs `sigaba verify` on the winning example.

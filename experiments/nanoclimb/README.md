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
  --order Echo
ncbin=${NANOCLIMB_BIN:-nanoclimb}
"$ncbin" eval --cd "$run"
```

Choose a fresh run directory. Use `--module` if the theorem and its declaring
module have different names. Fix the problem with `--problem` and list
algorithm names in decreasing priority with `--order`.
Each submission proves the exact physical cost for every sufficiently large κ.
Special cases on any finite set of indices leave the score unchanged.

Both [fixed circuits](../../docs/FIXED.md) and
[registry submissions](../../docs/CIRCUIT.md) count expanded physical NAND
gates. Each entry in `--order` must name a unique algorithm. The first
differing algorithm decides the result, smaller first.

## Certify a cost family once

The [sample](EchoCopy.lean) gives `Echo := (κ + 1) * 32` in `costs`.
Each of the κ + 1 selectors costs 32 gates. The `costs` block inside `proof`
proves the formula by name. Together the blocks generate `EchoCopy.costs`.
Both must cover every algorithm, including helpers. The `--order` option
chooses which algorithms to compare. A candidate that removes the loop must
prove the new formula `Echo := 32`. Replacing the selector by plain wiring gives zero.
Only the candidate's own formula and proof change. Neither depends on the
current best submission. No threshold or comparison proof against another
worker is required in the task configuration.

Use [the supported Size expressions](../../docs/CIRCUIT.md#certified-comparison-of-cost-functions)
for polynomials, powers of the rounded logarithm and exponentials such as
`Size.pow2 (Size.nthRoot 3 (Size.kappa ^ 2))`. The judge reads the exact
formula from the theorem, normalizes equal terms and compares every
coefficient in descending order. A missing theorem, an unsupported selected
formula or a missing algorithm fails evaluation. The evaluator never
falls back to sampling a few indices.

```sh
bin/sigaba circuit cost --project "$work/project" --module ExampleProject.EchoCopy \
  --submission ExampleProject.EchoCopy --json > "$work/nand.json"
bin/sigaba circuit score "$work/nand.json" --order Echo --json
```

The CLI and judge use the same ordered vector. Each entry in `values`
contains the terms of one certified cost function. NanoClimb receives one
numeric label for the order. Labels are comparable only within the run.
The initial label is zero even when every algorithm installs gates.
Use `values` for interpreting improvements.
Start a new run after changing the problem, order or evaluator.
The separate [`--steps` analysis](../../docs/CIRCUIT.md#exact-work-functions)
is available for studying source programs and reductions.

By default, the submission module and its imported submodules are editable.
Repeat `--keep path/to/File.lean` to select specific project-relative files in
the resolved closure. The problem module and its dependencies stay fixed.
Use `--brief FILE` for additional instructions. Review staged sources and the
brief before sending them to a worker provider.

## ExpLUT

The [ExpLUT submission](../../AdvancedCryptography/README.md#certified-nand-counts)
certifies all five submitted algorithms. This example gives setup first
priority. It initializes and evaluates a local seed without starting workers.

```sh
run=$(mktemp -d)/run
python3 -B experiments/nanoclimb/init.py "$run" --project AdvancedCryptography \
  --module PE.ExpLUT --submission AdvancedCryptography.ExpLUT \
  --problem AdvancedCryptography.PE.BranchingProgram.Growing.GrowingBranchingPE \
  --order setup,enc,keyGen,dec,Sim --jobs 4 --eval-timeout 14400
"${NANOCLIMB_BIN:-nanoclimb}" eval --cd "$run"
```

The seed supplies `nandParameters := NAND.parameters`. The judge freezes the
[public dimensions](../../AdvancedCryptography/PE/ExpLUT/NandCosts/Parameters.lean)
and their transitive imports. The [integer lengths](../../AdvancedCryptography/PE/ExpLUT/Dims/Lengths.lean)
are separate from the scheme, so `KeyGen`, `Eval`, the implementation
circuit and its NAND formulas remain editable. Every candidate must use
the same parameter declaration.

When terms have the same order but different named factors, the evaluator
[checks the coefficients](../../docs/CIRCUIT.md#rounded-public-dimensions)
against both neighbors before inserting the new vector. Opposing changes at
the first differing order make the comparison inconclusive. In that case the
candidate receives no label and the registry stays unchanged.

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
observed vectors under a SQLite write transaction. It compares integers
and reduced fractions exactly, including one-step differences above 2⁵³. If no label fits NanoClimb's comparison tolerance,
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

With `NANOCLIMB_BIN` set, the test runs a local two-turn mock worker
through the actual runner and Lean evaluator without provider credentials,
then runs `sigaba verify` on the winning example.

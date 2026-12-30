---
name: sigaba
description: Use SigabaNeo in Lean 4 to name DSL declarations, organize modules, check import boundaries, define problems, optimize circuits with NanoClimb and verify submissions.
---

# SigabaNeo

Use ordinary Lake packages and Lean imports. A build checks the project for development.
The independent verifier checks one closed submission. Supply a separately reviewed problem
when the identity of the problem matters.

Give each `sigaba primitive`, `sigaba assumption`, `sigaba oracle`, `sigaba problem` and
`sigaba submission` a name that identifies its contents and distinguishes it from related
declarations. Include the distinguishing feature when there are several variants. Avoid
generic names such as `Problem` or `Submission`. The DSL requires the exact, case-sensitive file stem
as the declaration name. Put `sigaba submission ExpLUT` in `ExpLUT.lean` and use a surrounding
`namespace` for qualification. Use one declaration per file. Place its helpers under the
matching directory, such as `ExpLUT/Impl/`.

Keep primitive modules limited to the interface and games. Give the problem its own parameters.
A specification must never import a submission or its helpers, even indirectly. Keep each
submission independent and extract shared operations into the library. Read the
[module layout rules](references/standard-library.md) before adding or moving files.

Before building, run `python3 -B "$CORE/python/check_layout.py" --project .` from the project's
Lean source root. When editing Core itself, run `python3 -B python/check_layout.py` at its root.
Fix every reported violation and rerun the check. Then build and verify.

In the prepared example project, run the following commands.

```sh
lake build
sigaba verify --project . --module ExampleProject.EchoIdentity \
  --theorem ExampleProject.EchoIdentity --json
```

Expect `verified` with scope `submission`. This establishes the theorem for its own declared goal.

| Task | Read |
| --- | --- |
| Set up Core and the CLI or prepare the example | [Installation](references/installation.md) |
| Translate a supplied definition into a problem for review | [Problem authoring](references/problem-authoring.md) |
| Read the five declarations and a closed submission | [DSL](references/dsl.md) |
| Find modules, import results and check their types | [Standard library](references/standard-library.md) |
| Check an approved problem, diagnose failures or evaluate a result | [Verification](references/verification.md) |

## Optimize a submission with NanoClimb

Use the adapter in `$CORE/experiments/nanoclimb/` with a provisioned Core and a local Lake
project. Its README includes a runnable example. Install NanoClimb on PATH or set
`NANOCLIMB_BIN`. From the project root, set `MODULE` and `THEOREM` to the declaring module and
submission name, `PROBLEM` to the qualified problem, `ORDER` to comma-separated algorithm
names in priority order. Every `sigaba submission U` has a `costs` block with one
`algorithm := expression` per algorithm, including helpers. Write each expression as a
`SigabaNeo.Size` term using `κ` for the index. In `proof`, give another `costs` block with
one `algorithm := proof` per name. This generates `U.costs`. Prove equality to the actual
installed gates for all sufficiently large indices. For shared rounded dimensions,
use `nandParameters := params` and keep the named `params` declaration and its imports
fixed. The ExpLUT example in `$CORE/experiments/nanoclimb/README.md` covers all five algorithms.
See `$CORE/docs/CIRCUIT.md` for the comparison rules.
Measure the seed without model calls.

```bash
run=$(mktemp -d)/run
ncbin=${NANOCLIMB_BIN:-nanoclimb}
python3 -B "$CORE/experiments/nanoclimb/init.py" "$run" --project . \
  --module "$MODULE" --submission "$THEOREM" --problem "$PROBLEM" \
  --order "$ORDER"
"$ncbin" eval --cd "$run"
```

Review the staged sources and brief before sharing them. Set `WORKER` and `MODEL` to the
chosen executable and model. Adapt the example limits to the requested budget. For multiple
turns use a worker supporting `--resume` and keep refereeing enabled.

```bash
"$ncbin" run --cd "$run" --no-apply --nc "$WORKER" --model "$MODEL" --workers 2 --legs 2
"$ncbin" status --cd "$run"
"$ncbin" eval --cd "$run" --best
```

Compare the certified NAND formulas in priority order, smaller first.
Finite changes tie in the family comparison. Numeric labels are local to one run. Start a fresh run if the objective or import graph changes.
Review the diff and copy the winning source changes from `$run/.nanoclimb/best/` into a
copy of the original project. Repeat the layout check and [verification](references/verification.md)
there using the same module and theorem. Supply `--against` for an approved problem snapshot
and `--ledger` when required. Report the verdict separately from the score.

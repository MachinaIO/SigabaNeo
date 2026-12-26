---
name: sigaba
description: Use SigabaNeo in Lean 4 to name DSL declarations, organize modules, check import boundaries, define problems and verify submissions.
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

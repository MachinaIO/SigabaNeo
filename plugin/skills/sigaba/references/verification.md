# Verify one submission

In the [prepared project](installation.md), use the module that declares the theorem
and its fully qualified Lean name. The CLI finds the nearest enclosing Lake package or
uses `--project DIR`. It stages the current sources, resolves the imports in isolation,
compiles them afresh, and checks the typed target, kernel replay and permitted axioms
in a separate process. It ignores previous reports and the project's build cache.

## Check the declared goal

```sh
sigaba verify --project . --module ExampleProject.EchoIdentity \
  --theorem ExampleProject.EchoIdentity --json
```

The following fields are a projection of a successful response.

```json
{
  "verdict": "verified",
  "scope": "submission",
  "module": "ExampleProject.EchoIdentity",
  "theorem": "ExampleProject.EchoIdentity",
  "approvedProblemMatched": null
}
```

This establishes the theorem for the problem selected by the submission. Another valid
problem can give the same scope.

## Check a reviewed problem

In the author's clean project, choose the module owning the problem and a new output
outside the project. In this example `work` is the parent directory created during setup.

```sh
sigaba statement snapshot --project . --module ExampleProject.Fixed \
  --problem ExampleProject.Fixed --out "$work/problem.json" --json
```

`checked_problem` means a snapshot was created. Review its source, imports, settings,
assumptions and pins with the author. Keep the approved file read-only to the submitter
and the recorded `approvalDigest` under independent control. A checksum alone cannot
authenticate approval.

After approval, run the following in the candidate project. The verifier recompiles the
reviewed specification from that file. The module paths, source bytes, options and fixed
imports in the approved closure must agree exactly. Other proof files may change.

```sh
sigaba verify --project . --module ExampleProject.EchoIdentity \
  --theorem ExampleProject.EchoIdentity --against "$work/problem.json" --json
```

Require the recorded `approvalDigest` and the following fields in the full result.

```json
{
  "verdict": "verified",
  "scope": "approved_problem",
  "problem": "ExampleProject.Fixed",
  "approvedProblemMatched": true
}
```

## Interpret the result

`--json` emits one object. Check the exit status, requested identity, `sourceDigest`,
`coreDigest`, `leanToolchain`, `dependencyDigest` and the evidence for the requested scope.
`replayed` lists the modules checked again. `axioms` lists Lean axioms used by the proof.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The submission's own
model assumptions are a separate part of its typed data.

| Exit | Interpretation | What to inspect |
| --- | --- | --- |
| 0 | Operation succeeded | For verification require `verified` at the requested scope. |
| 1 | Candidate rejected | Use `phase` and `diagnostic` to locate a build, binding, approval, replay or axiom failure. |
| 2 | Inconclusive | Check `sigaba doctor --json`, the lock, layout, reference, isolation, time limit and evidence. |

Use ordinary Lean libraries with a single Lake configuration and matching lock. For an
external path dependency grant only its intended directory with `--dependency NAME=DIR`.
Custom build steps, native plugins and extra Git dependencies are outside this verifier's
supported subset. Treat compiler diagnostics as untrusted text.

`lake build` supports development. Independent verification covers the named closed goal
including initial validity. To compare eligible submissions by their cost functions, use
`SigabaNeo.Standings.ranked` with a priority order and the generated
`U.nandCosts` evidence for each DSL entry. Inspect the formulas with `sigaba circuit cost --module M --submission U`.
The ranking compares certified NAND cost functions lexicographically. A comparison of
rounded dimensions can return `none`. Verification alone gives no ranking. For a
reviewer's report use `sigaba circuit report --module M --submission U --out out`.
A submission can include `paper := B`, a typed book of equations for that circuit.
`sigaba circuit check-tex --module M --submission U out/document.tex --verdict verdict.json`
compares the saved TeX with a fresh document and its mathematical formulas with the
supplied verification result. Both commands execute the selected local project.
Use the isolated verifier for a proof verdict and review the paper's notation and bindings.

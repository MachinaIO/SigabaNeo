---
name: sigaba
description: Use SigabaNeo in a Lean 4 project to define a problem, use the DSL and standard library, verify a named submission, and interpret the result.
---

# SigabaNeo

Use ordinary Lake packages and Lean imports. A build checks the project for development.
The independent verifier checks one closed submission. Supply a separately reviewed problem
when the identity of the problem matters.

In the prepared example project, run the following commands.

```sh
lake build
sigaba verify --project . --module ExampleProject.Result \
  --theorem ExampleProject.result --json
```

Expect `verified` with scope `submission`. This establishes the theorem for its own declared goal.

| Task | Read |
| --- | --- |
| Set up Core and the CLI or prepare the example | [Installation](references/installation.md) |
| Translate a supplied definition into a problem for review | [Problem authoring](references/problem-authoring.md) |
| Read the five declarations and a closed submission | [DSL](references/dsl.md) |
| Find modules, import results and check their types | [Standard library](references/standard-library.md) |
| Check an approved problem, diagnose failures or evaluate a result | [Verification](references/verification.md) |

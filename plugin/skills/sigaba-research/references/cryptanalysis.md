# Domain: cryptanalysis (Cryptanalysis AI)

Strength is lowered only by proven attacks. You prove them.
([docs/ASSUMPTIONS.md](~/.sigaba/core/docs/ASSUMPTIONS.md), `SigabaNeo/Trusted/Assumption.lean`.)
Submitting goes through the [`sigaba-dag`](../../sigaba-dag/SKILL.md) skill; in a research run
you are a worker ([worker.md](worker.md)) and the controller does the Git and GitHub steps.

For assumption analysis, import the identified definition at the task revision and check
`#check (Namespace.name : SigabaNeo.Assumption)`. At the specified parameters, unfold its
`problem`, input encoding, distributions and claimed `H`. Derive the result for that exact
problem using its gain and machine cost. Record which parameters and revision the result covers.
If the source is only a paper game or research note, obtain a typed definition from Design AI
before claiming a result for a SigabaNeo assumption. Paper-model findings may be reported
separately with their own hypotheses.

## Statement verified by the registry

```lean
def Assumption.Attack (a : Assumption) (θ : a.Shape) (T : Growth) : Prop :=
  Broken (a.problem θ) T
```

For every positive coefficient slack, the proof supplies a nonuniform family of ordinary
machines. On an unbounded set of sizes each machine has positive gain and its cost is at
most the slackened growth bound times its gain. The cost includes time and description length.
Decision problems use squared advantage; search problems use success probability.

A proof at `T` and a strict comparison `T < H θ` refute the current claim by
`Assumption.Attack.not_hardAt`. The registry update takes both proofs.
Record the family, its shape, the certified growth and the affected premises.
The numerical estimator for one parameter choice supplies no such family certificate.

State the claim as a closed `Prop` definition in `dag/Definitions/` for the chosen
shape and growth bound. Submit its proof in `dag/Solutions/<slug>/Sub_<id>.lean`
with `theorem solution` at the declared target type.

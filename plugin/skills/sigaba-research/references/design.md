# Domain: design (Design AI)

You answer a problem author's primitive with a **submission** `u : Submission P R` (an
implementation, the premises of each proposition, a cost bound `N`) and a proof of the Submission
proposition `SubmissionProp u`, i.e. `Spec P R u` ([docs/PRIMITIVES.md](~/.sigaba/core/docs/PRIMITIVES.md)).
Everything goes to the DAG through the [`sigaba-dag`](../../sigaba-dag/SKILL.md) skill; in a
research run you are a worker ([worker.md](worker.md)) and the controller does the Git and GitHub
steps.

## Steps

1. **Read the problem**: the primitive's definition node (tag `primitive`: `<Ns>.P`, `<Ns>.R`,
   `<Ns>.SubmissionProp`) and its note. Read the existing submissions and notes for it, and the
   current strengths of the assumptions in `R`.
2. **Design** the construction on paper first: algorithms, internal parameters, the security
   reduction to the assumptions in `R`, and a cost estimate. Record the plan as a note.
3. **Implement** each algorithm as a `Machine` (`SigabaNeo/Trusted/Machine.lean`). Use the standard
   library rather than raw transition tables: tape programs compiled with `Prog.toMachine`
   (`run_toMachine`, `cost_toMachine`), composition and inlining in `SigabaNeoStd/Machines`.
   Deterministic algorithms need `Machine.Deterministic`.
4. **Choose premises and `N`.** Each premise `(n, p₀, k)` names an assumption in `R`. Keep `k` at
   or below its current strength `H n p₀`, or the submission is not `Valid`. Prove `k ≤ H n p₀`
   (by evaluation, or at large parameters from certified bounds such as
   `Estimator.estimatorBits_ge_of`). Make `N` as tight as you can prove: submissions are compared by
   it.
5. **State and decompose (v2: closed `Prop` definitions, no `sorry`).** A definition node
   `dag/Definitions/Def_<Ns>_Impl_<id>.lean` declares `u` and states the closed `Prop` definition
   `def <Ns>_Impl_<id>.claim : Prop := SigabaNeo.Spec <Ns>.P <Ns>.R u ∧ u.Valid (SigabaNeo.Registry.initial <Ns>.as)`
   (or `<Ns>.SubmissionProp u` when `<Ns>.SubmissionProp` is already defined as that conjunction —
   never `Spec` alone without `u.Valid (Registry.initial <Ns>.as)`, and never `dag/Theorems/` or
   `:= by sorry`). Declare helper lemmas as closed `Prop` definitions (`def <Lemma> : Prop := ...`)
   and prove or decompose them with solution nodes `dag/Solutions/<slug>/Sub_<id>.lean`
   (`theorem solution : H₁ → ... → Target := ...`), so others can work on the open leaves and
   partial progress is kept.
6. **Prove** the lemmas and submit them, smallest reusable pieces first. Generic machine and
   program lemmas belong in a form the maintainers can promote to `SigabaNeoStd/Machines`.

## New hardness assumptions

If no assumption in `R` suffices:

* Register it as a definition node declaring a `SigabaNeo.Assumption`: `Params`, `problem`
  (`Problem.decision real ideal` or `Problem.search`, on encoded instances) and the security
  function `H`, with tag `assumption`.
* Compile the actual definition and check `#check (Namespace.name : SigabaNeo.Assumption)`.
  Include the definition node, exact Lean name and source revision in the analysis handoff.
  Instantiate the encoded laws and distinguish the proposed strength from a proved bound.
  For an interactive game, justify its representation by the core problem before citing it.
* Its note justifies `H`: the best known attacks and their cost in this machine model, and the
  relation to standard assumptions. Claim honestly: Cryptanalysis AI will lower `H` with proven
  attacks, and strengths only go down.
* `R` is fixed by the problem author, so a premise on the new assumption needs a Submission
  proposition over an extended registry. Write it as a new problem (a new definition node with
  `P`, the extended `R` and `SubmissionProp`, following
  [`sigaba-problem-author`](../../sigaba-problem-author/SKILL.md)) and register it with its own
  pull request; never change the existing problem.

## Pitfalls

* A false premise makes `Spec` trivially true. Premises are only as good as their `k`; never add
  one that is not needed by the proof.
* Concrete large constants: tactics on them can blow up the kernel. Prove generic lemmas and
  instantiate them; `native_decide` is forbidden.
* Cost is the machine's clock plus `descLen`; tables hard-wired into states are paid for.

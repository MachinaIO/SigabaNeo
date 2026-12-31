import SigabaNeoStd.Circuit.Asymptotic.Report
import SigabaNeoStd.Circuit.ExactWork
import SigabaNeoStd.Circuit.SubmissionReport

/-!
# Symbolic and pointwise exact costs of an implementation or a submission

The NAND report reads the submission's proof of its eventual costs.
The optional `only` list selects algorithms for a search objective.
Tape-step reports are a separate diagnostic for the source program.
-/

namespace SigabaNeo.Circuit.Report

open Lean Lean.Meta Lean.Elab Lean.Elab.Command

private def formulaJson (info : EnvInfo) : ExactWork.Formula → Json
  | .size e => e.json
  | .steps op ps => Json.mkObj [
      ("k", "steps"), ("component", op.component.name), ("hash", (componentInfo info op.component.name).hash),
      ("impl", op.impl.label), ("lean", (implInfo info op).const),
      ("params", .arr (ps.map Size.json).toArray)]
  | .add a b => Json.mkObj [("k", "add"), ("a", formulaJson info a), ("b", formulaJson info b)]
  | .scale n b => Json.mkObj [("k", "mul"), ("a", n.json), ("b", formulaJson info b)]
  | .sum i n b => Json.mkObj [("k", "sum"), ("i", i), ("n", n.json), ("body", formulaJson info b)]

/-- Combine only calls with the same step function and parameter list. Each pair of Component name
and implementation label is checked for a unique step function when the circuit is loaded. -/
private def deferredJson (info : EnvInfo) (d : ExactWork.Deferred) : Json := Id.run do
  let mut calls : Std.HashMap (String × String × List ℕ) ℕ := {}
  let mut order := #[]
  for t in d.terms.reverse do
    let key := (t.op.component.name, t.op.impl.label, t.params)
    if !calls.contains key then order := order.push key
    calls := calls.insert key (calls.getD key 0 + t.count)
  let mut rows := #[]
  for (component, label, params) in order do
    let count := calls.getD (component, label, params) 0
    let fn := (info.impls.find? fun m => m.component == component && m.label == label).map (·.const)
    rows := rows.push <| Json.mkObj [("component", component), ("hash", (componentInfo info component).hash),
      ("impl", label), ("lean", fn.getD ""), ("params", toJson params), ("count", count)]
  return Json.mkObj [("glue", d.glue), ("calls", .arr rows)]

def exactJson (g : Implementation) (info : EnvInfo) (index : Option ℕ)
    (deferSteps := false) : Json := Id.run do
  let errors := g.errors ++ hashErrors info
  let mut result := Json.mkObj [("schema", "sigaba-exact-cost/1"), ("unit", "programSteps"), ("name", g.name),
    ("errors", toJson errors)]
  if !errors.isEmpty then return result
  let desc := Program.descLen g
  result := result.setObjVal! "descriptionLength" (toJson desc)
  result := result.setObjVal! "sizes" (.arr (g.sizes.map fun (name, size) =>
    Json.mkObj [("name", name), ("expr", size.json)]).toArray)
  let mut algorithms := #[]
  for a in g.algorithms do
    let f := ExactWork.ofAlgorithm g a
    let mut row := Json.mkObj [("name", a.name)]
    if !deferSteps then
      row := row.setObjVal! "workExpr" (formulaJson info f)
      row := row.setObjVal! "inputBitsExpr" (ExactWork.inputSize g a).json
    if let some κ := index then
      let bits := Program.inputBits g κ a.inputs
      row := row.setObjVal! "inputBits" (toJson bits)
      if deferSteps then
        row := row.setObjVal! "deferred" (deferredJson info (f.specialize κ (g.sizeEnv κ) 1 {}))
      else
        let work := f.eval κ (g.sizeEnv κ)
        row := row.setObjVal! "work" (toJson work)
        row := row.setObjVal! "programCost" (toJson (1 + desc + (bits + work)))
    algorithms := algorithms.push row
  if let some κ := index then
    result := result.setObjVal! "kappa" (toJson κ)
  return result.setObjVal! "algorithms" (.arr algorithms)

private def printNand (i : Ident) (selected : Option (List String)) :
    CommandElabM Unit := do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let env ← getEnv
  let some owner := Check.moduleOf? env c | throwError "import the submission before scoring it"
  let (p, pm) ← ofExcept (Check.bindSubmission env owner c)
  let some (.defnInfo data) := env.find? (c ++ `data) | throwError "missing submission data"
  for n in [c,data.name] do
    for ax in ← liftCoreM (collectAxioms n) do
      unless Check.standardAxioms.contains ax do throwError "{n} depends on the axiom {ax}"
  let r ← liftTermElabM (asymptoticReport c p owner pm data selected)
  IO.println r.compress

private def printSteps (i : Ident) (submission : Bool) (index : Option ℕ)
    (deferSteps := false) : CommandElabM Unit := do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let (circuit, metadata) ← if submission then liftTermElabM <| Declaration.submissionInfo c
    else pure (c, Json.null)
  let (g, info) ← liftTermElabM <| unsafe loadImplementation circuit true
  let report := exactJson g info index deferSteps
  IO.println (if submission then report.setObjVal! "submission" metadata else report).compress

syntax "#circuit_cost " ident (" at " num)? : command
syntax "#submission_steps " ident (" at " num)? : command
syntax "#circuit_terms " ident " at " num : command
syntax "#submission_terms " ident " at " num : command
syntax "#nand_cost " ident (" only " "[" str,* "]")? : command

elab_rules : command
  | `(#circuit_cost $i:ident $[at $k:num]?) => printSteps i false (k.map (·.getNat))
  | `(#submission_steps $i:ident $[at $k:num]?) => printSteps i true (k.map (·.getNat))
  | `(#circuit_terms $i:ident at $k:num) => printSteps i false (some k.getNat) true
  | `(#submission_terms $i:ident at $k:num) => printSteps i true (some k.getNat) true
  | `(#nand_cost $i:ident $[only [$names:str,*]]?) =>
    printNand i (names.map fun ns => ns.getElems.toList.map (·.getString))

end SigabaNeo.Circuit.Report

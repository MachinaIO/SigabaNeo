import SigabaNeoStd.Circuit.ExactWork
import SigabaNeoStd.Circuit.SubmissionReport

/-!
# Symbolic and pointwise exact costs of an implementation or a submission

The full report contains size definitions and expressions for work and input preparation.
The optional `only` list requests a compact evaluation for a search objective. In that mode
`uniqueComponent` selects the whole circuit, including algorithms absent from the list.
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

/-- Calls of different implementations or sizes contribute their maximum, once per meaning.
An unexecuted body (zero rounds) contributes no calls. -/
def uniqueComponents (info : EnvInfo) (counts : ExactWork.Counts) : List (String × List String × ℕ) :=
  (info.components.map (·.hash)).eraseDups.filterMap fun hash =>
    let names := (info.components.filter fun component => component.hash == hash && counts.peaks.contains component.name).map (·.name)
    if names.isEmpty then none else
      some (hash, names, names.foldl (fun m s => max m (counts.peaks.getD s 0)) 0)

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
    (selected : Option (List String) := none) (deferSteps := false) : Json := Id.run do
  let errors := g.errors ++ hashErrors info
  let mut result := Json.mkObj [("schema", "sigaba-exact-cost/1"), ("unit", "programSteps"), ("name", g.name),
    ("errors", toJson errors)]
  if !errors.isEmpty then return result
  let allComponent := selected.all (·.contains "uniqueComponent")
  let desc := if selected.isNone then Program.descLen g else 0
  if selected.isNone then
    result := result.setObjVal! "descriptionLength" (toJson desc)
    result := result.setObjVal! "sizes" (.arr (g.sizes.map fun (name, size) =>
      Json.mkObj [("name", name), ("expr", size.json)]).toArray)
  let mut algorithms := #[]
  let mut total : ExactWork.Counts := {}
  for a in g.algorithms do
    if !allComponent && !selected.any (·.contains a.name) then continue
    let f := ExactWork.ofAlgorithm g a
    let mut row := Json.mkObj [("name", a.name)]
    if selected.isNone && !deferSteps then
      row := row.setObjVal! "workExpr" (formulaJson info f)
      row := row.setObjVal! "inputBitsExpr" (ExactWork.inputSize g a).json
    if let some κ := index then
      let bits := if selected.isNone then Program.inputBits g κ a.inputs else 0
      if selected.isNone then
        row := row.setObjVal! "inputBits" (toJson bits)
      if deferSteps then
        row := row.setObjVal! "deferred" (deferredJson info (f.specialize κ (g.sizeEnv κ) 1 {}))
      else
        let c := f.eval κ (g.sizeEnv κ)
        row := row.setObjVal! "work" (toJson c.work)
        if allComponent then total := total.plus c
        if selected.isNone then
          row := row.setObjVal! "programCost" (toJson (1 + desc + (bits + c.work)))
    algorithms := algorithms.push row
  if let some κ := index then
    result := result.setObjVal! "kappa" (toJson κ)
    if allComponent && !deferSteps then
      let terms := uniqueComponents info total
      result := result.setObjVal! "uniqueComponent" (toJson (terms.map (·.2.2)).sum)
      if selected.isNone then
        result := result.setObjVal! "uniqueComponents" (.arr (terms.map fun (hash, names, steps) =>
          Json.mkObj [("hash", hash), ("names", toJson names), ("steps", steps)]).toArray)
  return result.setObjVal! "algorithms" (.arr algorithms)

/-- Keep the search path independent of paper size. Reduce only the requested
specialization, using the problem's names and the expanded circuits. -/
def fixedCosts (p : Fixed.Problem) (u : Fixed.Submission p) (k : Nat) :
    List (String × Nat) :=
  (List.finRange p.count).map fun i => ((p.sig k i).name, (u.circuits k i).work)

private def fixedReport (c : Name) (k : Nat) (selected : Option (List String)) :
    CoreM Json := do
  let env ← getEnv
  let some owner := Check.moduleOf? env c | throwError "import the submission before scoring it"
  let (p, pm) ← ofExcept (Check.bindSubmission env owner c)
  let rows := mkApp3 (mkConst ``fixedCosts) (mkConst p) (mkConst (c ++ `data)) (toExpr k)
  let costs ← Paper.Inspect.listOf rows fun entry => do
    let pair ← Paper.Inspect.head entry
    unless pair.isAppOfArity ``Prod.mk 4 do throwError "expected an algorithm cost"
    return (← Fixed.Inspect.identifier (pair.getArg! 2), ← Fixed.Inspect.number (pair.getArg! 3))
  unless (costs.map Prod.fst).Nodup && !(costs.map Prod.fst).contains "gateKinds" do
    throwError "ambiguous fixed algorithm names"
  let algorithms := costs.filterMap fun (name, work) =>
    if selected.all (fun ns => ns.contains name || ns.contains "gateKinds") then
      some (Json.mkObj [("name", name), ("work", toJson work)])
    else none
  let metadata := Json.mkObj [("module", toJson owner.toString), ("theorem", toJson c.toString),
    ("problem", toJson p.toString), ("problemModule", toJson pm.toString)]
  return Json.mkObj [("schema", "sigaba-exact-cost/1"), ("unit", "NAND"),
    ("submission", metadata), ("kappa", toJson k), ("errors", .arr #[]),
    ("gateKinds", toJson (costs.any (fun e => e.2 > 0)).toNat), ("algorithms", toJson algorithms)]

/-- Exact gates for one interaction at the given public history length.
The reference compiler has a closed factor and a finite maximum for the output width.
Keep this maximum symbolic instead of executing the entire interaction tree. -/
private def controllerReport (c : Name) (k n : Nat) : MetaM Json := do
  let (_, metadata) ← Declaration.submissionInfo c
  let env ← getEnv
  let .defnInfo data ← getConstInfo (c ++ `data) | throwError "expected submission data"
  let problem := data.type.consumeMData.appFn!.appArg!.consumeMData
  let some p := problem.getAppFn.constName? | throwError "missing problem"
  let some info := (DSL.Surface.problemExt.getState env).find? p | throwError "unknown problem"
  let .inductInfo alg ← getConstInfo (info.prim ++ `Alg) | throwError "missing algorithms"
  let mut rows := #[]
  for a in alg.ctors do
    let actual := mkApp2 (data.value.consumeMData.getArg! 6) (toExpr k) (mkConst a)
    let body := actual.headBeta.consumeMData
    let mut row := Json.mkObj [("name", toJson a.getString!)]
    if body.isAppOfArity ``Controller.compile 2 then
      let width := mkApp3 (mkConst ``Controller.bits) (body.getArg! 0) (body.getArg! 1) (toExpr n)
      let factor := s!"4 * (2^{n} - 1)"
      row := row.setObjVal! "factor" (toJson factor)
      row := row.setObjVal! "width" (toJson (← ppExpr width).pretty)
      if n == 0 then row := row.setObjVal! "work" (toJson 0)
    else
      let cost ← mkAppM ``Controller.gates #[actual, toExpr n]
      row := row.setObjVal! "work" (toJson (← Fixed.Inspect.number cost))
    rows := rows.push row
  return Json.mkObj [("schema", "sigaba-exact-cost/1"), ("unit", "NAND"),
    ("historyBits", toJson n), ("submission", metadata), ("kappa", toJson k),
    ("errors", .arr #[]), ("algorithms", .arr rows)]

elab "#controller_cost " i:ident " at " k:num " history_bits " n:num : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let r ← liftTermElabM <| controllerReport c k.getNat n.getNat
  IO.println r.compress

private def printCost (i : Ident) (submission : Bool) (index : Option ℕ)
    (selected : Option (List String)) (deferSteps := false) : CommandElabM Unit := do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  if submission then
    if let some (.defnInfo data) := (← getEnv).find? (c ++ `data) then
      if data.type.consumeMData.isAppOfArity ``Fixed.Submission 1 then
        let some k := index | throwError "fixed submissions need a concrete index"
        if deferSteps then throwError "NAND circuits have no deferred tape steps"
        IO.println (← liftCoreM (fixedReport c k selected)).compress
        return
  let (circuit, metadata) ← if submission then liftTermElabM <| Declaration.submissionInfo c
    else pure (c, Json.null)
  let (g, info) ← liftTermElabM <| unsafe loadImplementation circuit true
  let report := exactJson g info index selected deferSteps
  IO.println (if submission then report.setObjVal! "submission" metadata else report).compress

/-- Print the exact cost functions and optionally evaluate them at κ. -/
syntax "#circuit_cost " ident (" at " num)? : command

/-- Resolve the circuit through the submission theorem before deriving or evaluating its costs. -/
syntax "#submission_cost " ident (" at " num (" only " "[" str,* "]")?)? : command
syntax "#circuit_terms " ident " at " num : command
syntax "#submission_terms " ident " at " num : command

elab_rules : command
  | `(#circuit_cost $i:ident $[at $k:num]?) =>
    printCost i false (k.map (·.getNat)) none
  | `(#submission_cost $i:ident) => printCost i true none none
  | `(#submission_cost $i:ident at $k:num $[only [$names:str,*]]?) =>
    printCost i true (some k.getNat) (names.map fun ns => ns.getElems.toList.map (·.getString))
  | `(#circuit_terms $i:ident at $k:num) => printCost i false (some k.getNat) none true
  | `(#submission_terms $i:ident at $k:num) => printCost i true (some k.getNat) none true

end SigabaNeo.Circuit.Report

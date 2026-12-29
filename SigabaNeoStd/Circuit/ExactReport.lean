import SigabaNeo.Standings
import SigabaNeoStd.Circuit.ExactWork
import SigabaNeoStd.Circuit.SubmissionReport

/-!
# Symbolic and pointwise exact costs of an implementation or a submission

Submission scores count the actual submitted NAND schedules. The optional
`only` list selects algorithms for a search objective. Tape-step reports are
a separate diagnostic for the source program.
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
  let mut total : ExactWork.Counts := {}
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
        let c := f.eval κ (g.sizeEnv κ)
        row := row.setObjVal! "work" (toJson c.work)
        total := total.plus c
        row := row.setObjVal! "programCost" (toJson (1 + desc + (bits + c.work)))
    algorithms := algorithms.push row
  if let some κ := index then
    result := result.setObjVal! "kappa" (toJson κ)
    if !deferSteps then
      let terms := uniqueComponents info total
      result := result.setObjVal! "uniqueComponent" (toJson (terms.map (·.2.2)).sum)
      result := result.setObjVal! "uniqueComponents" (.arr (terms.map fun (hash, names, steps) =>
          Json.mkObj [("hash", hash), ("names", toJson names), ("steps", steps)]).toArray)
  return result.setObjVal! "algorithms" (.arr algorithms)

/-- Keep the search path independent of paper size. Reduce only the requested
specialization, using the problem's names and the expanded circuits. -/
def fixedCosts (p : Fixed.Problem) (u : Fixed.Submission p) (k : Nat) :
    List (String × Nat) :=
  (List.finRange p.count).map fun i => ((p.sig k i).name, (u.circuits k i).work)

private def nandJson (metadata : Json) (k : Nat) (selected : Option (List String))
    (costs : List (String × Nat)) : CoreM Json := do
  unless unambiguous costs do
    throwError "ambiguous algorithm names"
  let algorithms := costs.filterMap fun (name, work) =>
    if selected.all (fun ns => ns.contains name || ns.contains "gateKinds") then
      some (Json.mkObj [("name", name), ("work", toJson work)])
    else none
  return Json.mkObj [("schema", "sigaba-exact-cost/1"), ("unit", "NAND"),
    ("backend", "submitted"), ("submission", metadata), ("kappa", toJson k),
    ("errors", .arr #[]), ("gateKinds", toJson (gateKinds costs)),
    ("algorithms", toJson algorithms)]

private def fixedReport (c p owner pm : Name) (k : Nat) (selected : Option (List String)) :
    CoreM Json := do
  let rows := mkApp3 (mkConst ``fixedCosts) (mkConst p) (mkConst (c ++ `data)) (toExpr k)
  let costs ← Paper.Inspect.listOf rows fun entry => do
    let pair ← Paper.Inspect.head entry
    unless pair.isAppOfArity ``Prod.mk 4 do throwError "expected an algorithm cost"
    return (← Fixed.Inspect.identifier (pair.getArg! 2), ← Fixed.Inspect.number (pair.getArg! 3))
  let metadata := Json.mkObj [("module", toJson owner.toString), ("theorem", toJson c.toString),
    ("problem", toJson p.toString), ("problemModule", toJson pm.toString)]
  nandJson metadata k selected costs

/-- Only evaluate the two projections used for costing. A submission may use a
noncomputable paper or proof, and its family may differ from the standard one. -/
private def registryReport (c : Name) (data : DefinitionVal) (k : Nat)
    (selected : Option (List String)) : MetaM Json := do
  let (decl, metadata) ← Declaration.submissionInfo c
  let impl := mkConst decl
  let projected := mkApp (data.value.consumeMData.getArg! 6) impl
  let actual ← mkAppM ``Submission.network #[mkConst data.name]
  match Kernel.isDefEq (← getEnv) (← getLCtx) actual projected with
  | .ok true => pure ()
  | .ok false => throwError "network does not match {data.name}"
  | .error e => throwError "{e.toMessageData (← getOptions)}"
  let e ← reportExpr (← mkAppM ``Prod.mk #[impl, projected])
  let (g, network) ← unsafe evalExpr (Implementation × (Nat → String → Direct.Plan)) (← inferType e) e
  unless g.errors.isEmpty do throwError "{g.errors}"
  let costs := networkCosts g network k
  let sizes := Json.mkObj (g.sizes.map fun (name,_) => (name, toJson (g.sizeEnv k name)))
  return (← nandJson metadata k selected costs).setObjVal! "evaluatedSizes" sizes

private def printNand (i : Ident) (k : Nat) (selected : Option (List String)) :
    CommandElabM Unit := do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let env ← getEnv
  let some owner := Check.moduleOf? env c | throwError "import the submission before scoring it"
  let (p, pm) ← ofExcept (Check.bindSubmission env owner c)
  let some (.defnInfo data) := env.find? (c ++ `data) | throwError "missing submission data"
  for n in [c,data.name] do
    for ax in ← liftCoreM (collectAxioms n) do
      unless Check.standardAxioms.contains ax do throwError "{n} depends on the axiom {ax}"
  let r ← if data.type.consumeMData.isAppOfArity ``Fixed.Submission 1 then
      liftCoreM (fixedReport c p owner pm k selected)
    else liftTermElabM (registryReport c data k selected)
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
syntax "#submission_cost " ident " at " num (" only " "[" str,* "]")? : command
syntax "#nand_cost " ident " at " num (" only " "[" str,* "]")? : command

elab_rules : command
  | `(#circuit_cost $i:ident $[at $k:num]?) => printSteps i false (k.map (·.getNat))
  | `(#submission_steps $i:ident $[at $k:num]?) => printSteps i true (k.map (·.getNat))
  | `(#circuit_terms $i:ident at $k:num) => printSteps i false (some k.getNat) true
  | `(#submission_terms $i:ident at $k:num) => printSteps i true (some k.getNat) true
  | `(#submission_cost $i:ident at $k:num $[only [$names:str,*]]?) =>
    printNand i k.getNat (names.map fun ns => ns.getElems.toList.map (·.getString))
  | `(#nand_cost $i:ident at $k:num $[only [$names:str,*]]?) =>
    printNand i k.getNat (names.map fun ns => ns.getElems.toList.map (·.getString))

end SigabaNeo.Circuit.Report

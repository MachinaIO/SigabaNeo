import Lean
import SigabaNeo.Trusted.Fixed.Inspect
import SigabaNeo.Trusted.Paper.Inspect

/-!
Independent checks for ordinary Lake modules. This file is loaded by the pinned Lean
executable. No command or initializer from the requested module runs in this process.
The request and the read-only module directory are supplied by the verifier.
-/

open Lean Elab Command

namespace SigabaNeo.Check

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?

/-- The two parameters and five fields of a closed submission, including its paper.
Keep the verifier, circuit reporter and independent ledger reader on the same constructor. -/
def isSubmissionCtor (value : Expr) : Bool :=
  value.consumeMData.isAppOfArity `SigabaNeo.Submission.mk 7

def runCore (env : Environment) (x : CoreM α) : IO α := do
  let ctx : Core.Context := { fileName := "<sigaba-neo>", fileMap := default, maxHeartbeats := 0 }
  return (← x.toIO ctx { env }).1

/-- Reconstruct the registry from the problem's own assumption family. A problem may have
type or parameter holes. Its application in the submission supplies their exact values. -/
private def problemIndex (env : Environment) (owner p : Name) : Except String Expr := do
  for n in [p, p ++ `assumptions, p ++ `registry] do
    unless moduleOf? env n == some owner do
      throw s!"problem declaration {n} is not owned by {owner}"
    let some (.defnInfo d) := env.find? n | throw s!"expected problem definition {n}"
    unless d.levelParams.isEmpty && d.safety == .safe do
      throw s!"expected a closed problem definition {n}"
  let some (.defnInfo prim) := env.find? p | throw s!"missing problem {p}"
  let some (.defnInfo families) := env.find? (p ++ `assumptions)
    | throw s!"missing assumptions of {p}"
  let some (.defnInfo registry) := env.find? (p ++ `registry)
    | throw s!"missing registry of {p}"
  let .forallE _ index family _ := families.type.consumeMData
    | throw s!"invalid assumption family of {p}"
  unless prim.type.getForallBody.isConstOf `SigabaNeo.Primitive &&
      family.isConstOf `SigabaNeo.Assumption &&
      registry.value.consumeMData ==
        mkApp2 (mkConst `SigabaNeo.Registry.of) index (mkConst (p ++ `assumptions)) do
    throw s!"invalid primitive or registry of {p}"
  return index

/-- The new target has its own problem type. The core owns both constructors
and the goal. A fixed submission can never discharge a legacy problem. -/
private def fixedProblem (env : Environment) (owner p : Name) : Bool := Id.run do
  let some (.defnInfo d) := env.find? p | return false
  return moduleOf? env p == some owner && d.levelParams.isEmpty && d.safety == .safe &&
    d.type.consumeMData.isConstOf ``SigabaNeo.Fixed.Problem &&
    [``SigabaNeo.Fixed.Submission, ``SigabaNeo.Fixed.Submission.Goal,
      ``SigabaNeo.Fixed.Problem].all fun name ↦
        moduleOf? env name == some `SigabaNeo.Trusted.Fixed.Submission

/-- Get the problem from the type of the actual data. Build the expected target with trusted
constants. Neither the theorem's pretty-printed statement nor its target alias defines it. -/
def bindSubmission (env : Environment) (owner u : Name) : Except String (Name × Name) := do
  let some (.thmInfo proof) := env.find? u | throw s!"there is no theorem {u}"
  for n in [u, u ++ `data, u ++ `target] do
    unless moduleOf? env n == some owner do throw s!"{n} is not declared by {owner}"
  let bad := s!"expected a closed submission {u} for {u}.data"
  let some (.defnInfo target) := env.find? (u ++ `target) | throw bad
  let some (.defnInfo data) := env.find? (u ++ `data) | throw bad
  let ty := data.type.consumeMData
  unless proof.levelParams.isEmpty && proof.type == mkConst (u ++ `target) &&
      target.levelParams.isEmpty && data.levelParams.isEmpty &&
      target.safety == .safe && data.safety == .safe do throw bad
  if ty.isAppOfArity ``SigabaNeo.Fixed.Submission 1 then
    let some p := ty.appArg!.consumeMData.constName? | throw bad
    let some problemOwner := moduleOf? env p | throw bad
    let goal := mkApp2 (mkConst ``SigabaNeo.Fixed.Submission.Goal) (mkConst p)
      (mkConst (u ++ `data))
    unless fixedProblem env problemOwner p &&
        data.value.consumeMData.isAppOfArity ``SigabaNeo.Fixed.Submission.mk 2 &&
        target.value.consumeMData == goal do throw bad
    return (p, problemOwner)
  unless ty.isAppOfArity `SigabaNeo.Submission 2 &&
      isSubmissionCtor data.value do
    throw bad
  let primitive := ty.appFn!.appArg!.consumeMData
  let some p := primitive.getAppFn.constName? | throw bad
  let some problemOwner := moduleOf? env p | throw bad
  let index ← problemIndex env problemOwner p
  let goal := mkApp4 (mkConst `SigabaNeo.Submission.Goal) index primitive
    (mkConst (p ++ `assumptions)) (mkConst (u ++ `data))
  unless ty.appArg!.consumeMData == mkConst (p ++ `registry) &&
      target.value.consumeMData == goal do throw bad
  return (p, problemOwner)

/-- The two compiler-generated families accompanying recursive definitions and data types.
Check their shape and owner before exempting their native auxiliaries from the source policy. -/
private def compilerAux (env : Environment) (mod : Name) : Name → Bool
  | n@(.str f "_unsafe_rec") => match env.find? n, env.find? f with
    | some (.defnInfo d), some (.defnInfo g) =>
      d.safety == .partial && g.safety == .safe && moduleOf? env f == some mod
    | _, _ => false
  | n@(.str (.str t "ctorIdx") "_impl") => match env.find? n with
    | some (.defnInfo d) => d.safety == .unsafe && dataType t
    | _ => false
  | n@(.str t "ctorIdx") => match env.find? n with
    | some (.defnInfo d) => d.safety == .safe && dataType t &&
      Compiler.getImplementedBy? env n == some (n ++ `_impl)
    | _ => false
  | _ => false
where
  dataType (t : Name) : Bool := match env.find? t with
    | some (.inductInfo i) => moduleOf? env t == some mod && resultSort i.type
    | _ => false
  resultSort : Expr → Bool
    | .forallE _ _ b _ => resultSort b
    | .sort l => l.isNeverZero
    | _ => false

/-- Kernel replay skips partial and unsafe definitions. Exclude user-written ones in the
selected source closure. Opaque proofs and hypotheses are checked by replay and axiom use. -/
private def forbiddenCode (env : Environment) (modules : NameSet) : Array String := Id.run do
  let mut issues := #[]
  for mod in modules do
    let some i := env.getModuleIdx? mod | continue
    for ci in env.header.moduleData[i.toNat]!.constants do
      if compilerAux env mod ci.name then continue
      let why := if ci.isUnsafe then "unsafe" else if ci.isPartial then "partial"
        else if (Compiler.getImplementedBy? env ci.name).isSome then "implemented_by"
        else if isExtern env ci.name then "extern" else ""
      if !why.isEmpty then issues := issues.push s!"{ci.name} is {why}"
  return issues

/-- The actual local part of a problem's import closure, independent of the Lake plan. -/
private def localClosure (env : Environment) (root : Name) (sources : NameSet) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while let m :: tail := todo do
    todo := tail
    if seen.contains m || !sources.contains m then continue
    seen := seen.insert m
    if let some i := env.getModuleIdx? m then
      todo := env.header.moduleData[i.toNat]!.imports.toList.map (·.module) ++ todo
  return seen

/-- Recheck all safe declarations from the requested modules on a disjoint import base. -/
def replayModules (env : Environment) (modules : Array Name) : IO Environment := do
  let replay : NameSet := .ofList modules.toList
  let imports := env.header.moduleNames.filter (!replay.contains ·)
  let base ← importModules (imports.map ({module := ·})) {}
  for m in base.header.moduleNames do
    if replay.contains m then throw <| IO.userError s!"replay base already contains {m}"
  let mut new : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in env.constants.map₁.toList do
    if (moduleOf? env n).any replay.contains then new := new.insert n ci
  return .ofKernelEnv (← base.toKernelEnv.replay new)

/-- Compute the dependencies from the replayed terms, without imported axiom summaries. -/
def proofAxioms (env : Environment) (n : Name) : IO (Array Name) :=
  runCore env (collectAxioms n)

private def projectCheck (request : Json) : IO Json := do
  let field (k : String) := IO.ofExcept (request.getObjValAs? String k)
  let module := (← field "module").toName
  let scope ← field "scope"
  let u := (← field "theorem").toName
  let expected := (← field "problem").toName
  let expectedOwner := (← field "problemModule").toName
  let sources := (← IO.ofExcept (request.getObjValAs? (Array String) "localModules")).map
    String.toName
  let approved := (← IO.ofExcept (request.getObjValAs? (Array String) "approvedModules")).map
    String.toName
  let identity := [("requestId", toJson (← field "requestId")), ("scope", toJson scope),
    ("module", toJson module), ("theorem", toJson (← field "theorem"))]
  let reject (phase message : String) := Json.mkObj <| identity ++
    [("verdict", Json.str "rejected"), ("phase", toJson phase), ("diagnostic", toJson message)]
  let env ← importModules #[{module}] {} (loadExts := false)
  let mut replay := #[]
  let mut loaded := #[]
  for m in env.header.moduleNames do
    let path := (← findOLean m).toString
    let isLocal := path.startsWith "/modules/"
    if path.startsWith "/libroot/SigabaNeo/" && !(m == `SigabaNeo ||
        (`SigabaNeo.Trusted).isPrefixOf m || m == `SigabaNeo.Standings ||
        m.getRoot == `SigabaNeoStd || m.getRoot == `SigabaNeoDSL ||
        m.getRoot == `SigabaNeoLatex) then
      return reject "ownership" s!"unexpected module in the Core installation: {m}"
    if isLocal then loaded := loaded.push m
    if isLocal || m.getRoot == `SigabaNeoStd || m.getRoot == `SigabaNeoDSL ||
        m == `SigabaNeo.Standings || m.getRoot == `SigabaNeoLatex then
      replay := replay.push m
  unless loaded.size == sources.size && sources.all loaded.contains &&
      replay.contains module do
    return reject "ownership" "imported modules differ from the selected source closure"
  let locals := NameSet.ofList loaded.toList
  let issues := forbiddenCode env locals
  unless issues.isEmpty do return reject "replay" (String.intercalate "\n" (issues.take 10).toList)
  let legacy := moduleOf? env `SigabaNeo.Submission.Goal == some `SigabaNeo.Trusted.Submission &&
      moduleOf? env `SigabaNeo.Submission == some `SigabaNeo.Trusted.Submission &&
      moduleOf? env `SigabaNeo.Registry.of == some `SigabaNeo.Trusted.Assumption
  let (p, owner) ← if scope == "problem" then do
      unless fixedProblem env module expected do
        if let .error err := problemIndex env module expected then return reject "binding" err
      pure (expected, module)
    else do
      match bindSubmission env module u with
      | .ok pair => pure pair
      | .error msg => return reject "binding" msg
  let fixed := fixedProblem env owner p
  unless legacy || fixed do return reject "binding" "missing trusted submission vocabulary"
  if scope == "approved_problem" && (p != expected || owner != expectedOwner) then
    return reject "approval" s!"expected {expected} in {expectedOwner}, found {p} in {owner}"
  if scope == "approved_problem" then
    let actual := localClosure env owner locals
    unless approved.contains owner && !approved.contains module &&
        actual.size == approved.size && approved.all actual.contains do
      return reject "approval" "loaded problem closure differs from the approved source closure"
  let checked ← try replayModules env replay
    catch e => return reject "replay" s!"kernel replay failed: {e}"
  let mut axioms : NameSet := {}
  -- Include the data explicitly. Mathematical run laws are fields of the submitted book.
  let roots := if scope == "problem" then
      (if fixed then [p] else [p, p ++ `registry])
    else [u, u ++ `data]
  for n in roots do
    unless checked.contains n do return reject "replay" s!"missing replayed declaration {n}"
    for ax in ← proofAxioms checked n do
      unless standardAxioms.contains ax do return reject "axioms" s!"{n} depends on the axiom {ax}"
      axioms := axioms.insert ax
  let paper ← if scope == "problem" then pure Json.null else do
    try
      if fixed then runCore checked (SigabaNeo.Fixed.Inspect.evidence p (u ++ `data))
      else runCore checked (SigabaNeo.Paper.Inspect.evidence (u ++ `data))
    catch e => return reject "binding" s!"could not read the replayed paper: {e}"
  return Json.mkObj <| identity ++ [
    ("paper", paper),
    ("verdict", Json.str (if scope == "problem" then "checked_problem" else "verified")),
    ("problem", toJson p), ("problemModule", toJson owner),
    ("replayedModules", toJson replay.size), ("replayed", toJson replay),
    ("axioms", toJson (axioms.toArray.qsort Name.lt))]

/-- This command consumes only the verifier's request in the fresh check sandbox. -/
elab "#sigaba_verify" : command => do
  let request ← IO.ofExcept (Json.parse (← IO.FS.readFile "/request.json"))
  let result ← projectCheck request
  IO.FS.writeFile "/out/result.json" (result.compress ++ "\n")

end SigabaNeo.Check

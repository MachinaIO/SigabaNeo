import SigabaNeoStd.Circuit.Report
import SigabaNeoDSL.Syntax.Commands
import SigabaNeoLatex

/-!
# Metadata of a closed DSL submission

This describes the declarations in the current environment. The independent checker is
responsible for proof replay, approval of a problem and the axiom policy.
-/

namespace SigabaNeo.Circuit.Report.Declaration

open Lean Lean.Meta

private def owner (env : Environment) (n : Name) : Name :=
  (SigabaNeo.Check.moduleOf? env n).getD env.mainModule

private def definitionOf (env : Environment) (n mod : Name) : MetaM DefinitionVal := do
  let some (.defnInfo d) := env.find? n | throwError "expected definition {n}"
  unless d.levelParams.isEmpty && d.safety == .safe && owner env n == mod do
    throwError "expected a closed definition {n} from {mod}"
  return d

private def termText (e : Expr) : MetaM String :=
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.proofs true) do
    return (← ppExpr e).pretty 120

private def indexName (names : Array Name) (e : Expr) : MetaM Name := do
  let i ← whnf (mkProj ``Fin 0 e)
  let some n ← getNatValue? i | throwError "cannot read index in {e}"
  let some name := names[n]? | throwError "index {n} outside the problem declarations"
  return name

private def entries (e : Expr) : MetaM (Array Expr) := do
  let some xs ← getListLit? (← whnf e) | throwError "expected a list of submission entries in {e}"
  return xs

private def requirement (info : DSL.Surface.ProblemInfo) (deps : Expr) (ctor : Name) :
    MetaM Json := do
  let mut names : Array Name := #[]
  let mut premises := #[]
  for entry in ← entries (mkApp deps (mkConst ctor)) do
    let value ← whnf entry
    unless value.isAppOfArity ``SigabaNeo.Premise.mk 5 do
      throwError "cannot read premise {entry} of requirement {ctor}"
    let fields := value.getAppArgs
    let name ← indexName info.assumptions fields[1]!
    names := names.push name
    premises := premises.push <| Json.mkObj [
      ("assumption", toJson name), ("shape", toJson (← termText fields[2]!)),
      ("size", toJson (← termText fields[3]!)), ("growth", toJson (← termText fields[4]!)),
      ("term", toJson (← termText entry))]
  let name := ctor.replacePrefix (info.prim ++ `Req) .anonymous
  return Json.mkObj [("name", toJson name), ("assumptions", toJson names),
    ("premises", .arr premises)]

/-- Inspect a closed DSL theorem and return its circuit constant and declaration metadata.
The fields are read from the constructor of the theorem's own submission data. -/
def submissionInfo (c : Name) : MetaM (Name × Json) := do
  let env ← getEnv
  let some (.thmInfo proof) := env.find? c | throwError "expected a submission theorem {c}"
  let mod := owner env c
  let target ← definitionOf env (c ++ `target) mod
  let data ← definitionOf env (c ++ `data) mod
  let ty := data.type.consumeMData
  let value := data.value.consumeMData
  unless proof.levelParams.isEmpty && proof.type == mkConst target.name &&
      ty.isAppOfArity ``SigabaNeo.Submission 2 &&
      SigabaNeo.Check.isSubmissionCtor value do
    throwError "expected a closed submission theorem {c} for {data.name}"
  let prim := ty.appFn!.appArg!.consumeMData
  let some p := prim.getAppFn.constName? | throwError "missing problem in {data.name}"
  let some info := (DSL.Surface.problemExt.getState env).find? p
    | throwError "{p} is not a DSL problem"
  let pmod := owner env p
  let _ ← definitionOf env p pmod
  let families ← definitionOf env (p ++ `assumptions) pmod
  let registry ← definitionOf env (p ++ `registry) pmod
  let .forallE _ index family _ := families.type.consumeMData
    | throwError "invalid family of assumptions for {p}"
  let goal := mkApp4 (mkConst ``SigabaNeo.Submission.Goal) index prim
    (mkConst families.name) (mkConst data.name)
  unless family.isConstOf ``SigabaNeo.Assumption &&
      registry.value.consumeMData == mkApp2 (mkConst ``SigabaNeo.Registry.of) index
        (mkConst families.name) &&
      ty.appArg!.consumeMData == mkConst registry.name &&
      target.value.consumeMData == goal do
    throwError "target or registry of {c} does not match {p} and {data.name}"
  let args := value.getAppArgs
  let some impl := args[3]!.consumeMData.constName?
    | throwError "the circuit of {data.name} must be a named implementation constant"
  let oracles ← (← entries args[2]!).mapM (indexName info.oracles)
  let .inductInfo req ← getConstInfo (info.prim ++ `Req)
    | throwError "missing requirement enumeration for {info.prim}"
  let requirements ← req.ctors.mapM (requirement info args[4]!)
  let assumptions := requirements.flatMap fun req =>
    ((req.getObjValD "assumptions").getArr?.toOption.getD #[]).toList
  return (impl, Json.mkObj [
    ("assumptions", .arr assumptions.eraseDups.toArray),
    ("theorem", toJson c), ("module", toJson mod), ("problem", toJson p),
    ("problemModule", toJson pmod), ("implementation", toJson impl),
    ("oracles", toJson oracles), ("requirements", toJson requirements)])

open Lean.Elab Lean.Elab.Command

/-- Report the named implementation projected from a closed DSL submission. The list of
assumptions comes from the premises of the requirements in that same declaration. -/
elab "#submission_report " i:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let (impl, metadata) ← liftTermElabM <| submissionInfo c
  let circuit ← liftTermElabM <| unsafe implementationJson impl
  let paper ← liftTermElabM <| SigabaNeoLatex.extract c sourceOf
  let report := (circuit.setObjVal! "submission" metadata).setObjVal! "paper" paper
  IO.println (report.setObjVal! "assumptions" (metadata.getObjValD "assumptions")).compress

end SigabaNeo.Circuit.Report.Declaration

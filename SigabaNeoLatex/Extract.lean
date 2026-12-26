import SigabaNeoLatex.Article
import SigabaNeo.Trusted.Paper.Inspect
import SigabaNeo.Trusted.Submission
import SigabaNeo.Trusted.Check

/-!
# Read the paper owned by a closed submission

Only the small, first-order layout is reduced. In particular the report does not run a
sampler, simulate a Turing machine, inspect a proof script for formulas, or accept a
companion file. The kernel compares the reified result with the projection from the book.
-/

namespace SigabaNeoLatex

open Lean Meta SigabaNeo.Paper

private def rootName (value : Expr) (kind : String) : MetaM Name := do
  let some c := value.consumeMData.constName?
    | throwError "the paper's {kind} must be a named definition"
  let some (.defnInfo d) := (← getEnv).find? c
    | throwError "the paper's {kind} is not a definition"
  unless d.levelParams.isEmpty && d.safety == .safe do
    throwError "expected a closed, safe paper {kind}"
  return c

/-- The source appendix includes the mathematical interface, its helper declarations and
the draw. These bindings and the input domain are subject to the same review as IR meanings. -/
private def definitions (roots : Array Name) (source : Name → MetaM String) :
    MetaM (Array Json) := do
  let env ← getEnv
  let mut todo := roots.toList
  let mut seen : NameSet := {}
  let mut result := #[]
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some (.defnInfo d) := env.find? name | continue
    if d.safety != .safe then throwError "unsafe definition in presentation: {name}"
    result := result.push (Json.mkObj [("name", toJson name), ("source", toJson (← source name))])
    let deps := d.value.getUsedConstants.filter fun c ↦
      !c.isInternal && !c.isImplementationDetail &&
      (roots.any fun root ↦ root.getPrefix.isPrefixOf c)
    todo := todo ++ (deps.qsort Name.lt).toList
  return result

private def readPage (page : Inspect.View) (source : Name → MetaM String) : MetaM Json := do
  let model ← rootName page.model "model"
  let draw ← rootName page.draw "draw"
  let defs ← definitions #[model, draw] source
  return Json.mkObj [("algorithm", page.algorithm), ("positive", toJson page.positive),
    ("interactive", toJson page.interactive), ("model", toJson model), ("draw", toJson draw),
    ("plan", paragraphPlan page.algorithm page.layout),
    ("layout", layoutJson page.layout), ("definitions", .arr defs)]

/-- Project the book from the data of the selected theorem. Exclude arbitrary axioms even
for a local report. Independent verification remains the responsibility of the verifier. -/
def extract (theoremName : Name) (source : Name → MetaM String) : MetaM Json := do
  let dataName := theoremName ++ `data
  for root in [theoremName, dataName] do
    for ax in ← Lean.collectAxioms root do
      unless SigabaNeo.Check.standardAxioms.contains ax do
        throwError "cannot publish the paper: {root} uses {ax}"
  let some doc ← Inspect.read dataName
    | return Json.mkObj [("mode", "trace"), ("pages", .arr #[])]
  let header ← rootName doc.header "parameter schedule"
  let entries ← doc.pages.mapM fun p ↦ readPage p source
  return Json.mkObj [("mode", "equations"), ("pages", .arr entries),
    ("parameters", .arr (doc.parameters.map formulaJson).toArray),
    ("fixedSizes", .arr (doc.fixedSizes.map fun (name, key) ↦
      Json.mkObj [("name", name), ("symbol", formulaJson (.atom key))]).toArray),
    ("header", Json.mkObj [("name", toJson header), ("source", toJson (← source header))]),
    ("notation", notationJson (doc.pages.toList.map (·.layout))),
    ("macros", macros), ("readback", toJson ``Page.certified)]

end SigabaNeoLatex

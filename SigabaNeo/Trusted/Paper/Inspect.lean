import SigabaNeo.Trusted.Paper
import SigabaNeo.Trusted.Paper.ReadLayout

namespace SigabaNeo.Paper.Inspect
open Lean Meta

structure View where
  algorithm : String
  positive : Bool
  interactive : Bool
  model : Expr
  draw : Expr
  layout : Layout

private def readPage (p : Expr) : CoreM View := do
  let value ← head p
  unless value.isAppOf ``Page.mk do throwError "expected a paper page"
  let some name := getStringValue? (← head (mkProj ``Page 0 p))
    | throwError "cannot read paper algorithm name"
  let start ← head (mkProj ``Page 1 p)
  let positive := start.isConstOf ``Start.positive
  unless positive || start.isConstOf ``Start.all do throwError "cannot read the parameter domain"
  let law ← head (mkProj ``Page 4 p)
  let interactive := law.isAppOf ``Law.interactive
  unless interactive || law.isAppOf ``Law.closed do throwError "missing run law"
  check (mkProj ``Page 0 p) (toExpr name)
  check (mkProj ``Page 1 p) start
  check (mkProj ``Page 4 p) law
  let layout ← readLayout (mkApp3 (mkConst ``Page.layout) (value.getArg! 0) (value.getArg! 1) p)
  return ⟨name, positive, interactive, value.getArg! 4, law.getArg! (law.getAppNumArgs - 2), layout⟩

structure Document where
  header : Expr
  parameters : List Formula
  fixedSizes : List (String × Symbol)
  pages : Array View

/-- `Submission.paper` is the fourth field of the checked constructor. -/
def read (dataName : Name) : CoreM (Option Document) := do
  let original := mkProj `SigabaNeo.Submission 3 (mkConst dataName)
  let book ← head original
  check original book
  if book.isAppOf ``Book.trace then return none
  unless book.isAppOf ``Book.equations do throwError "expected a presentation book"
  let header := book.getArg! 2
  let formulas := mkApp2 (mkConst ``Header.equations) (book.getArg! 0) header
  let params ← listOf formulas formula
  check formulas (toExpr params)
  let names := mkApp2 (mkConst ``Header.fixedSizes) (book.getArg! 0) header
  let fixedSizes ← listOf names fun term ↦ do
    let pair ← head term
    unless pair.isAppOfArity ``Prod.mk 4 do throwError "invalid fixed size"
    let some name := getStringValue? (← head (pair.getArg! 2)) | throwError "invalid size name"
    return (name, ← enumValue Symbol.all (pair.getArg! 3))
  check names (toExpr fixedSizes)
  return some ⟨header, params, fixedSizes, (← listOf (book.getArg! 4) readPage).toArray⟩

/-- The verdict records the ordered TeX produced from the checked layout. The renderer
is a reviewed convention. No TeX is read from the submission. -/
def evidence (dataName : Name) : CoreM Json := do
  let some doc ← read dataName | return Json.mkObj [("mode", "trace"), ("pages", .arr #[])]
  let pages := doc.pages.map fun v ↦
    Json.mkObj [("algorithm", v.algorithm), ("positive", toJson v.positive),
      ("interactive", toJson v.interactive),
      ("arguments", toJson (v.layout.arguments.map Formula.latex)),
      ("draws", toJson (v.layout.samples.map Formula.latex)),
      ("inputs", toJson (v.layout.inputs.map Symbol.latex)),
      ("equations", toJson (v.layout.equations.map Formula.latex)),
      ("outputs", toJson (v.layout.outputs.map Symbol.latex))]
  return Json.mkObj [("mode", "equations"), ("parameters", toJson (doc.parameters.map Formula.latex)),
    ("fixedSizes", toJson (doc.fixedSizes.map fun (name, key) ↦ (name, key.latex))),
    ("pages", .arr pages)]

end SigabaNeo.Paper.Inspect

import SigabaNeo.Trusted.Paper
import Lean

/-!
# Kernel-checked projection of a paper

The report and the isolated verifier share this reader. It only inspects constructor terms
and uses kernel conversion. It does not evaluate compiled code from the submission.
-/

namespace SigabaNeo.Paper.Inspect

open Lean Meta

deriving instance Lean.ToExpr for SigabaNeo.Paper.Symbol
deriving instance Lean.ToExpr for SigabaNeo.Paper.Unary
deriving instance Lean.ToExpr for SigabaNeo.Paper.Binary
deriving instance Lean.ToExpr for SigabaNeo.Paper.Formula
deriving instance Lean.ToExpr for SigabaNeo.Paper.Layout

structure View where
  algorithm : String
  positive : Bool
  interactive : Bool
  model : Expr
  draw : Expr
  layout : Layout

private def check (original value : Expr) : CoreM Unit := do
  match Kernel.isDefEq (← getEnv) {} original value with
  | .ok true => return
  | .ok false => throwError "the paper does not match the submission"
  | .error err => throwError "{err.toMessageData (← getOptions)}"

private def head (e : Expr) : CoreM Expr := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok value => return value
  | .error err => throwError "{err.toMessageData (← getOptions)}"

private def enumValue {α} [ToExpr α] (values : List α) (e : Expr) : CoreM α := do
  let value ← head e
  let some item := values.find? fun v ↦ toExpr v == value
    | throwError "unknown paper symbol or operation"
  return item

private inductive Work where
  | visit (e : Expr)
  | unary (op : Unary)
  | binary (op : Binary)

/-- Read the small constructor tree without running any elaborator extensions. The
replayed kernel environment has no table of imported executable declarations. -/
private def formula (e : Expr) : CoreM Formula := do
  let mut todo := [Work.visit e]
  let mut stack : List Formula := []
  while let task :: rest := todo do
    todo := rest
    match task with
    | .visit expr =>
      let v ← head expr
      if v.isAppOfArity ``Formula.atom 1 then
        stack := .atom (← enumValue Symbol.all (v.getArg! 0)) :: stack
      else if v.isAppOfArity ``Formula.unary 2 then
        let op ← enumValue Unary.all (v.getArg! 0)
        todo := .visit (v.getArg! 1) :: .unary op :: todo
      else if v.isAppOfArity ``Formula.binary 3 then
        let op ← enumValue Binary.all (v.getArg! 0)
        todo := .visit (v.getArg! 1) :: .visit (v.getArg! 2) :: .binary op :: todo
      else throwError "unknown paper formula"
    | .unary op =>
      let x :: xs := stack | throwError "missing operand"
      stack := .unary op x :: xs
    | .binary op =>
      let y :: x :: xs := stack | throwError "missing operands"
      stack := .binary op x y :: xs
  let [result] := stack | throwError "invalid formula"
  return result

private def listOf {α} (e : Expr) (read : Expr → CoreM α) : CoreM (List α) := do
  let mut cursor := e
  let mut result := #[]
  repeat
    let node ← head cursor
    if node.isAppOf ``List.nil then break
    unless node.isAppOfArity ``List.cons 3 do throwError "invalid paper list"
    result := result.push (← read (node.getArg! 1))
    cursor := node.getArg! 2
  return result.toList

private def readLayout (e : Expr) : CoreM Layout := do
  let v ← head e
  unless v.isAppOfArity ``Layout.mk 5 do throwError "expected a paper layout"
  let sym := enumValue Symbol.all
  let binding := fun term : Expr ↦ do
    let row ← head term
    unless row.isAppOfArity ``Prod.mk 4 do throwError "expected a name and a formula"
    return (← sym (row.getArg! 2), ← formula (row.getArg! 3))
  let args := v.getAppArgs
  let l : Layout := ⟨← listOf args[0]! sym, ← listOf args[1]! binding,
    ← listOf args[2]! sym, ← listOf args[3]! binding, ← listOf args[4]! formula⟩
  check e (toExpr l)
  unless l.valid && l.formulas.all (fun f ↦ Formula.parse f.latex == some f) do
    throwError "invalid paper layout or failed formula readback"
  return l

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
  unless params.all (fun f ↦ Formula.parse f.latex == some f) do
    throwError "failed parameter readback"
  let names := mkApp2 (mkConst ``Header.fixedSizes) (book.getArg! 0) header
  let fixedSizes ← listOf names fun term ↦ do
    let pair ← head term
    unless pair.isAppOfArity ``Prod.mk 4 do throwError "invalid fixed size"
    let some name := getStringValue? (← head (pair.getArg! 2)) | throwError "invalid size name"
    return (name, ← enumValue Symbol.all (pair.getArg! 3))
  check names (toExpr fixedSizes)
  return some ⟨header, params, fixedSizes, (← listOf (book.getArg! 4) readPage).toArray⟩

/-- The isolated verdict carries the exact ordered strings, with no source paths, free
prose, proof scripts or generated HTML. -/
def evidence (dataName : Name) : CoreM Json := do
  let some doc ← read dataName | return Json.mkObj [("mode", "trace"), ("pages", .arr #[])]
  let pages := doc.pages.map fun v ↦
    Json.mkObj [("algorithm", v.algorithm), ("positive", toJson v.positive),
      ("interactive", toJson v.interactive),
      ("arguments", toJson (v.layout.arguments.map Formula.latex)),
      ("draws", toJson (v.layout.samples.map Formula.latex)),
      ("inputs", toJson (v.layout.inputs.map Symbol.token)),
      ("equations", toJson (v.layout.equations.map Formula.latex)),
      ("outputs", toJson (v.layout.outputs.map Symbol.token))]
  return Json.mkObj [("mode", "equations"), ("parameters", toJson (doc.parameters.map Formula.latex)),
    ("fixedSizes", toJson (doc.fixedSizes.map fun (name, key) ↦ (name, key.token))),
    ("pages", .arr pages)]

end SigabaNeo.Paper.Inspect

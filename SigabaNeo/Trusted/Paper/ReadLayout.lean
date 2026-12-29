import SigabaNeo.Trusted.Paper.Layout
import SigabaNeo.Trusted.Paper.Notation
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

def check (original value : Expr) : CoreM Unit := do
  match Kernel.isDefEq (← getEnv) {} original value with
  | .ok true => return
  | .ok false => throwError "the paper does not match the submission"
  | .error err => throwError "{err.toMessageData (← getOptions)}"

def head (e : Expr) : CoreM Expr := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok value => return value
  | .error err => throwError "{err.toMessageData (← getOptions)}"

def enumValue {α} [ToExpr α] (values : List α) (e : Expr) : CoreM α := do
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
def formula (e : Expr) : CoreM Formula := do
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

def listOf {α} (e : Expr) (read : Expr → CoreM α) : CoreM (List α) := do
  let mut cursor := e
  let mut result := #[]
  repeat
    let node ← head cursor
    if node.isAppOf ``List.nil then break
    unless node.isAppOfArity ``List.cons 3 do throwError "invalid paper list"
    result := result.push (← read (node.getArg! 1))
    cursor := node.getArg! 2
  return result.toList

def readLayout (e : Expr) : CoreM Layout := do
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
  unless l.valid do throwError "invalid paper layout"
  return l

end SigabaNeo.Paper.Inspect

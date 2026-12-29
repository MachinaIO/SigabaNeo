import SigabaNeo.Trusted.Fixed.Submission
import SigabaNeo.Trusted.Paper.ReadLayout

/-! # Kernel extraction for fixed algorithms and all transitively referenced definitions -/
namespace SigabaNeo.Fixed.Inspect

open Lean Meta Paper Paper.Inspect

private def string (e : Expr) : CoreM String := do
  let some s := getStringValue? (← head e) | throwError "expected a string literal"
  check e (toExpr s)
  return s

def number (e : Expr) : CoreM Nat := do
  let mut v ← head e
  let mut n := 0
  while v.isAppOfArity ``Nat.succ 1 do
    n := n + 1
    v ← head v.appArg!
  let some k := v.rawNatLit? <|> v.nat? | throwError "expected a closed natural number"
  check e (toExpr (k+n))
  return k+n

def identifier (e : Expr) : CoreM String := do
  let s ← string e
  unless !s.isEmpty && s.toList.all Char.isAlpha do throwError "invalid algorithm or subcircuit identifier"
  return s

private def trace (e : Expr) : CoreM String := do
  let parts ← listOf e fun token ↦ do
    let t ← head token
    if t.isAppOfArity ``Fixed.Token.number 1 then return toString (← number t.appArg!)
    if t.isAppOfArity ``Fixed.Token.text 1 then return ← string t.appArg!
    if t.isAppOfArity ``Fixed.Token.name 1 then
      return "\\mathsf{" ++ (← identifier t.appArg!) ++ "}"
    throwError "invalid fixed trace"
  return String.join parts

private def page (e : Expr) : CoreM (String × Bool × Json) := do
  let v ← head e
  unless v.isAppOfArity ``Fixed.Row.mk 8 do throwError "expected a fixed page"
  let name ← identifier (v.getArg! 0)
  let main := (← head (v.getArg! 1)).isConstOf ``Bool.true
  check (v.getArg! 1) (toExpr main)
  let l ← readLayout (v.getArg! 2)
  let signature ← trace (v.getArg! 3)
  let body ← trace (v.getArg! 4)
  let work ← number (v.getArg! 5)
  let span ← number (v.getArg! 6)
  let coins ← number (v.getArg! 7)
  let draws := if coins == 0 then [] else
    [Symbol.r.latex ++ " \\xleftarrow{\\$} \\{0,\\ldots,2^{" ++ toString coins ++ "}-1\\}"]
  let key := if main then name else name ++ ":" ++ signature
  return (key, main, Json.mkObj [
    ("algorithm", toJson name), ("subcircuit", toJson (!main)), ("positive", toJson false),
    ("interactive", toJson false), ("signature", toJson signature), ("trace", toJson body),
    ("work", toJson work), ("span", toJson span), ("coins", toJson coins),
    ("arguments", toJson (l.arguments.map Formula.latex)), ("draws", toJson draws),
    ("inputs", toJson (l.inputs.map Symbol.latex)), ("equations", toJson (l.equations.map Formula.latex)),
    ("outputs", toJson (l.outputs.map Symbol.latex))])

def evidence (p data : Name) : CoreM Json := do
  let k ← number (mkProj ``Fixed.Problem 3 (mkConst p))
  let rows := mkApp2 (mkConst ``Fixed.Submission.rows) (mkConst p) (mkConst data)
  let mut pages := #[]
  let mut seen : List (String × Json) := []
  for (key, main, item) in ← listOf rows page do
    if let some prev := seen.lookup key then
      unless !main && prev == item do throwError "ambiguous algorithm or subcircuit name {key}"
    else
      pages := pages.push item
      seen := (key, item) :: seen
  return Json.mkObj [("mode", "equations"), ("model", "fixed"), ("index", toJson k),
    ("parameters", .arr #[]), ("fixedSizes", .arr #[]), ("pages", .arr pages)]

end SigabaNeo.Fixed.Inspect

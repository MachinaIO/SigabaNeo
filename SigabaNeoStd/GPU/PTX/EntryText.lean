import Lean.Elab.Term
import SigabaNeoStd.GPU.ABI

/-! Extract a single entry from a generated nvcc module. The PTX decoder
consumes one entry at a time. Retain the version, target, address size and
the external shared storage used by that entry. The result is a literal
and is checked against the original module by the CUDA regression. -/

namespace SigabaNeo.Hardware
open Lean Elab Term

def isolateEntry (text symbol : String) : Except String String := do
  let lines := text.splitOn "\n"
  let version :: target :: width :: _ := lines.dropWhile fun l => !(l.startsWith ".version ")
    | throw "missing PTX header"
  unless target.startsWith ".target " && width == ".address_size 64" do
    throw "unexpected PTX header"
  let start := ".visible .entry " ++ symbol ++ "("
  let [_, rest] := text.splitOn ("\n" ++ start)
    | throw s!"expected one entry named {symbol}"
  let body :: _ :: _ := rest.splitOn "\n}\n"
    | throw s!"unterminated PTX entry {symbol}"
  let externs := lines.filter fun line =>
    line.startsWith ".extern " && body.contains ((line.splitOn " ").getLast!.takeWhile (· != '[')).toString
  return String.intercalate "\n" ([version, target, width] ++ externs ++ [start ++ body, "}", ""])

elab "ptx_entry " symbol:str " from " src:term : term => do
  let e ← elabTerm src (some (mkConst ``String))
  let .lit (.strVal text) := e | throwError "expected an included PTX literal"
  match isolateEntry text symbol.getString with
  | .ok entry => return mkStrLit entry
  | .error msg => throwError "{msg}"

end SigabaNeo.Hardware

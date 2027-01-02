import Lean.Elab.Term
import SigabaNeoStd.GPU.ABI

/-! Extract one entry and its dependencies from an nvcc module. The result
is a literal. The CUDA regression checks the extraction against the original
module and the kernel checks the decoding of that literal. -/

namespace SigabaNeo.Hardware
open Lean Elab Term

private structure DeviceFunction where
  name : String
  forward : Bool
  source : String

/-- nvcc writes the prototype with the opening parenthesis on the following
line. Only the outer function body ends with an unindented closing brace. -/
private def deviceFunction (chunk : String) : Except String DeviceFunction := do
  let lines := chunk.splitOn "\n"
  let head :: _ := lines | throw "missing device function header"
  let forward := !head.endsWith "("
  let name := ((head.dropSuffix "(").toString.splitOn " ").getLast!
  let stop := if forward then ";" else "}"
  let body := lines.takeWhile (· != stop)
  unless body.length < lines.length && !name.isEmpty do
    throw s!"malformed PTX device function {name}"
  return ⟨name, forward, ".func " ++ String.intercalate "\n" (body ++ [stop, ""])⟩

private def dependencies (text entry : String) : Except String (String × String) := do
  if !entry.contains "call" then return ("", "")
  let functions ← ((text.splitOn "\n.func ").drop 1).mapM deviceFunction
  let mut used := []
  let mut source := entry
  for _ in [:functions.length] do
    let fresh := functions.filter fun f =>
      !f.forward && !used.contains f.name && source.contains (f.name ++ ",")
    if fresh.isEmpty then break
    used := used ++ fresh.map (·.name)
    source := String.join (fresh.map (·.source))
  let (decls, defs) := (functions.filter fun f => used.contains f.name).partition (·.forward)
  return (String.join (decls.map (·.source)), String.join (defs.map (·.source)))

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
  let entry := start ++ body ++ "\n}\n"
  let (decls, defs) ← dependencies text entry
  let source := entry ++ defs
  let storage := lines.filter fun line =>
    (line.startsWith ".extern " || line.startsWith ".shared ") &&
      source.contains ((line.splitOn " ").getLast!.takeWhile (· != '[')).toString
  return String.intercalate "\n" [version, target, width, ""] ++ decls ++
    String.join (storage.map (· ++ "\n")) ++ source

elab "ptx_entry " symbol:str " from " src:term : term => do
  let e ← elabTerm src (some (mkConst ``String))
  let .lit (.strVal text) := e | throwError "expected an included PTX literal"
  match isolateEntry text symbol.getString with
  | .ok entry => return mkStrLit entry
  | .error msg => throwError "{msg}"

end SigabaNeo.Hardware

import Front.Prog

/-! Decode the runtime CUDA module independently of the reference execution proofs. -/

open Lachesis.Front in
private def checkPtx (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  let some (.word ".version" :: .word _ :: .word ".target" :: tokens) := lex text
    | throw (IO.userError s!"invalid PTX header in {path}")
  let tops ← IO.ofExcept (targetsOf tokens >>= topsOf)
  let names := tops.filterMap fun | .entry name .. => some name | _ => none
  unless names.length == 20 do
    throw (IO.userError s!"expected 20 MP12 kernels in {path}, got {names.length}")
  unless (names.filter (·.contains "5Shape")).length == 16 do
    throw (IO.userError "expected 16 entries taking the runtime parameter record")
  for name in names do
    match decodeKernelText text (some name) with
    | .ok kernel =>
      if name.contains "5Shape" then
        let some param := kernel.params.head?
          | throw (IO.userError s!"no runtime argument in {name}")
        unless param.name == name ++ "_param_0" && param.size == 112 && param.align == 8 do
          throw (IO.userError s!"incorrect parameter layout in {name}")
      if name.contains "5Tower" then
        let some tower := kernel.params[1]?
          | throw (IO.userError s!"no CRT argument in {name}")
        unless tower.size == 64 && tower.align == 16 do
          throw (IO.userError s!"incorrect CRT argument layout in {name}")
    | .error e => throw (IO.userError s!"cannot decode {name} in {path}, {e}")
  IO.println s!"Decoded all {names.length} kernels in {path}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a PTX file")
  checkPtx path

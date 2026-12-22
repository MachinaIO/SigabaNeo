import ExpLUT.InitGrid
open Lachesis Lachesis.Front ExpLUT ExpLUT.InitPTX ExpLUT.InitPTX.Verify

/-- Check exactly the static premise used by the grid theorems.
No input memory, live-in values, expected outputs or replay results. -/
def main : IO Unit := do
  let mut count := 0
  for t in [InitPTX.Task.setup,.companion,.enc,.key] do
    for b in [false,true] do
      let a : Mode := ⟨t,b⟩
      let src ← IO.FS.readFile ("generated/entries/" ++ a.name ++ ".ptx")
      let .ok d := decodeKernelText src (some a.name) | throw (IO.userError "decode failed")
      unless codeReady a d do throw (IO.userError s!"failed codeReady for {a.name}")
      let n := a.n*variants a
      count := count+n
      IO.println s!"codeReady=true {a.name} lanes={a.n} variants={variants a} cases={n}"
      (← IO.getStdout).flush
  IO.println s!"PASS {count} cases"

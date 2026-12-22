import ExpLUT.InitRingFormula
open Lachesis Lachesis.Front ExpLUT ExpLUT.InitPTX ExpLUT.InitPTX.Verify ExpLUT.InitPTX.Ring

def main (args : List String) : IO Unit := do
  for task in [Task.companion,Task.enc,Task.key] do
    let name := match task with | .companion => "companion" | .enc => "enc" | _ => "key"
    if !args.isEmpty && !args.contains name then continue
    for b in [false,true] do
      let a : Mode := ⟨task,b⟩
      let src ← IO.FS.readFile ("generated/entries/" ++ a.name ++ ".ptx")
      let .ok d := decodeKernelText src (some a.name) | throw (IO.userError "decode failed")
      let cs := d.body.toArray
      let start ← IO.monoMsNow
      IO.println s!"checking {a.name} body={cs.size} lanes={a.n} variants={variants a}"
      (← IO.getStdout).flush
      unless Formula.verify a cs do
        throw (IO.userError s!"formula mismatch in {a.name}")
      IO.println s!"PASS {name} L={a.L} cases={variants a*a.n} ms={(← IO.monoMsNow)-start}"
      (← IO.getStdout).flush
      (← IO.getStdout).flush

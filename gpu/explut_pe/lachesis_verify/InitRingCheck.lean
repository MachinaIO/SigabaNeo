import ExpLUT.InitRingReference
open Lachesis Lachesis.Front ExpLUT ExpLUT.InitPTX ExpLUT.InitPTX.Verify ExpLUT.InitPTX.Ring

def main (args : List String) : IO Unit := do
  for b in [false,true] do
    let a : Mode := ⟨.setup,b⟩
    if !args.isEmpty && !args.contains (toString a.L) then continue
    let src ← IO.FS.readFile ("generated/entries/" ++ a.name ++ ".ptx")
    let .ok d := decodeKernelText src (some a.name) | throw (IO.userError "decode failed")
    IO.println s!"checking {a.name} body={d.body.length} lanes={a.n}"
    (← IO.getStdout).flush
    unless setupCheck b d.body.toArray do throw (IO.userError s!"mismatch in {a.name}")
    IO.println s!"PASS setupCheck L={a.L} words={a.n*32*a.L}"
    (← IO.getStdout).flush

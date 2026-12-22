import ExpLUT.InitLift

/-! Executable diagnostics for arithmetic lifting. Static sites ignore
control flow. Dynamic counts sample one public lane, not a benchmark. -/
open Lachesis Lachesis.Front ExpLUT ExpLUT.InitPTX ExpLUT.InitPTX.Verify

def counts (l : List Group) : String := Id.run do
  let mut a := 0
  let mut b := 0
  let mut c := 0
  let mut d := 0
  let mut e := 0
  for g in l do
    match g with
    | .simple _ => e := e+1
    | .arith (.sum ..) => a := a+1
    | .arith (.diff ..) => b := b+1
    | .arith (.shoup ..) => c := c+1
    | .arith (.recip ..) => d := d+1
  return s!"sum={a} diff={b} shoup={c} reciprocal={d} other={e}"

def main : IO Unit := do
  for t in [InitPTX.Task.setup,.companion,.enc,.key] do
    for b in [false,true] do
      let a : Mode := ⟨t,b⟩
      let src ← IO.FS.readFile ("generated/entries/" ++ a.name ++ ".ptx")
      let .ok d := decodeKernelText src (some a.name) | throw (IO.userError "decode failed")
      let l := d.body.map fun instr => match instr with
        | (none,.alu op dst xs) => Act.alu op dst xs
        | _ => .nop
      IO.println s!"STATIC {a.name} {counts (compress l.length l [])}"
      let c := variant a 0 (variants a-1)
      IO.println s!"LANE0 {a.name} {counts (operations c d.body.toArray)}"
      (← IO.getStdout).flush
  IO.println "PASS"

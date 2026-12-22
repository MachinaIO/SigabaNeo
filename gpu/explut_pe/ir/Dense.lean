import ExpLUT.IRSchedule

/-! The same four graphs generate each schedule in the dense replay suite. -/
open ExpLUT

def main (args : List String) : IO Unit := do
  let [name] := args | throw (IO.userError "usage: Dense.lean FILE")
  let src ← IO.FS.readFile name
  for (limbs,rows) in [(4,24),(7,126)] do
    for steps in [1,2] do
      let s : Shape := ⟨limbs,rows,steps⟩
      let some js := irPlan s src | throw (IO.userError "unrecognized graph")
      let grids := js.filter fun j => match j.2 with
        | .grid .. => true
        | .host _ => false
      -- One final grid is handled separately by the decoder checker.
      unless grids.length+1 == 8+40*steps && js.length == 14+41*steps do
        throw (IO.userError "dense schedule count")
      let invalid := src.replace "decode ref 0" "decode ref 0\ndecode ref 1"
      unless (irPlan s invalid).isNone do throw (IO.userError "accepted unsupported rewrite")
      IO.println s!"Dense limbs={limbs} rows={rows} steps={steps} grids={grids.length+1} host={js.length-grids.length}"

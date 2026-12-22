import ExpLUT.PEGrid
import ExpLUT.SwitchCode
import ExpLUT.DigitCode
import ExpLUT.HelperCode
import ExpLUT.SeedCode
import ExpLUT.StreamApply
import ExpLUT.FlowFactorReady

open Lachesis Lachesis.Front ExpLUT

/-- Exercise rejection paths with the same decoded launch metadata. -/
private def auditFlow (name : String) (d : KDecoded) : IO Unit := do
  let wide := name.contains "ILi7E"
  if ["peSwitch", "peDigits", "peProduct", "peLut", "peEnc", "peCompanion"].any
      (fun kernel => name.contains kernel) then
    unless Flow.verified d do
      throw (IO.userError s!"Register invariant failed in {name}")
    IO.println s!"Checked register flow in {name}"
  if name.contains "peFactor" then
    unless Flow.factorReady wide d do
      throw (IO.userError s!"Factor ABI, control or registers changed in {name}")
    if Flow.factorReady wide {d with sregs := d.sregs.reverse} then
      throw (IO.userError s!"Accepted a factor launch with swapped thread registers in {name}")
    if Flow.factorCert (!wide) d then
      throw (IO.userError s!"Accepted the wrong factor layout in {name}")
    for ins in [(none,Instr.alu .mov 3 [.reg 3]), (none,.bra d.body.length),
        (none,.alu (.bfi 64) 3 [.imm 0,.imm 0,.imm 256,.imm 1])] do
      if Flow.verified {d with body := [ins,(none,.exit)]} then
        throw (IO.userError s!"Accepted an invalid register control in {name}")
    IO.println s!"Checked factor ABI, projection and five negative controls in {name}"
  if name.contains "peSample" then
    unless Flow.verified d (Flow.samplerRules wide) do
      throw (IO.userError s!"Sample register invariant failed in {name}")
    if Flow.verified d then
      throw (IO.userError s!"Lost conditional sample joins in {name}")
    IO.println s!"Checked sample success joins and missing-rule control in {name}"

private def applyLayout (d : KDecoded) (n fail r : Nat) : Bool :=
  d.sregs == [.ctaid .x,.ntid .x,.tid .x] &&
  decide (d.body.take 18 = applyGuard n fail) && decide (d.body.drop fail = applyFailure r)

/-- Bound every branch and check the family of memory events. The nine
    streaming diagnostics can exchange their shared failure flag. -/
def recognized (stream : Bool) (size : Nat) : Instr Reg → Bool
  | .alu op _ xs => xs.length == op.arity
  | .bra pc => pc < size
  | .ld .weak _ k ds _ => [1,2,4,8].contains k && [1,2,4].contains ds.length
  | .st .weak _ k _ xs => [1,2,4,8].contains k && [1,2,4].contains xs.length
  | .atom (.strong (.relaxed,.relaxed) .gpu) (.sp .global) 4 .exch _ _ [.imm 1] => stream
  | .exit => true
  | _ => false

/-- Audit the full inventory, including the entries outside dispatch.ptx.
    Each input is an unchanged entry preceded by its module header. -/
def main (names : List String) : IO Unit := do
  for name in names do
    let text ← IO.FS.readFile s!"generated/entries/{name}.ptx"
    match decodeKernelText text (some name) with
    | .error msg => throw (IO.userError s!"Rejected {name}: {msg}")
    | .ok d =>
      if name.startsWith "_ZN6explut2pe" then auditFlow name d
      if name.startsWith "_ZN6explut2pe" && !checkPEGrid d then
        throw (IO.userError s!"Unrecognized PE lane guard in {name}")
      if name.contains "peSwitch" then
        let k := Switch.kernel (if name.contains "ILi4E" then 4 else 7)
        unless decide (d.body = k.body) && d.sregs == k.sregs &&
            reprStr d.V.vars == reprStr k.V.vars do
          throw (IO.userError s!"Switch template changed in {name}")
      if name.contains "peDigits" then
        let k := Digit.kernel (if name.contains "ILi4E" then 4 else 7)
        unless decide (d.body = k.body) && d.sregs == k.sregs &&
            reprStr d.V.vars == reprStr k.V.vars do
          throw (IO.userError s!"Digit template changed in {name}")
      if name.contains "peHelper" then
        let k := Helper.kernel (if name.contains "ILi4E" then 4 else 7)
        unless decide (d.body = k.body) && d.sregs == k.sregs &&
            reprStr d.V.vars == reprStr k.V.vars do
          throw (IO.userError s!"Helper template changed in {name}")
      if name.contains "peMul" then
        let L := if name.contains "ILi4E" then 4 else 7
        if L = 4 then
          unless decide (d.body.drop 39 = Projection.start4) &&
              decide (d.body.drop 115 = Projection.reduction) &&
              decide (d.body.drop 147 = Projection.program) do
            throw (IO.userError s!"peMul projection template changed in {name}")
        let k := MulStage.kernel L (d.body.take (MulStage.startPC L))
        unless decide (d.body = k.body) && d.sregs == k.sregs &&
            reprStr d.V.vars == reprStr k.V.vars do
          throw (IO.userError s!"peMul transform-to-exit template changed in {name}")
      let stream := name.startsWith "_Z12streamKernel"
      if stream && name.contains "RoundTile" then
        unless d.sregs == [.ctaid .x,.ntid .x,.tid .x] &&
            decide (d.body.take 30 = roundGuard) && decide (d.body.drop 504 = roundFailure) do
          throw (IO.userError s!"RoundTile rejection path changed in {name}")
      if stream && name.contains "ApplyTile" then
        let ok := if name.contains "ILm16E" then applyLayout d 16 1034 809
                  else applyLayout d 32768 1033 808
        unless ok do throw (IO.userError s!"ApplyTile rejection path changed in {name}")
      let n := d.body.length
      unless d.ext.isNone && d.dirs.isEmpty && !d.peers && !d.paired &&
          d.warned.unfused == 0 && d.warned.guardedUni == 0 do
        throw (IO.userError s!"Unexpected launch metadata in {name}")
      if let some line := d.body.find? (fun line => !recognized stream n line.2) then
        throw (IO.userError s!"Unexpected instruction in {name}: {reprStr line}")
      let atoms := d.body.countP (fun line => line.2 matches .atom ..)
      unless atoms == (if stream then 1 else 0) do
        throw (IO.userError s!"Unexpected atomic count in {name}")
      if stream then
        let pc := d.body.findIdx fun line => line.2 matches .atom ..
        unless d.body[pc]? matches some (none,.atom ..) do
          throw (IO.userError s!"Guarded atomic in {name}")
        unless d.body[pc+1]? matches some (none,.exit) do
          throw (IO.userError s!"Missing exit after exchange in {name}")
      IO.println s!"Decoded module entry {name} ({d.body.length} lines)"

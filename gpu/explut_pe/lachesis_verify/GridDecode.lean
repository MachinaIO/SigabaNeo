import ExpLUT.PEGrid

open Lachesis Lachesis.Front ExpLUT
namespace Lachesis
deriving instance DecidableEq for Instr
end Lachesis

/-- Bound every branch and check the family of memory events. The nine
    streaming diagnostics can exchange their shared failure flag. -/
def recognized (stream : Bool) (size : Nat) : Instr Reg → Bool
  | .alu op _ xs => xs.length == op.arity
  | .bra pc => pc < size
  | .ld .weak _ k ds _ => [1,2,4,8].contains k && [1,2,4].contains ds.length
  | .st .weak _ k _ xs => [1,2,4,8].contains k && [1,2,4].contains xs.length
  | .atom _ (.sp .global) 4 .exch _ _ [.imm 1] => stream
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
      if name.startsWith "_ZN6explut2pe" && !checkPEGrid d then
        throw (IO.userError s!"Unrecognized PE lane guard in {name}")
      let stream := name.startsWith "_Z12streamKernel"
      let n := d.body.length
      unless d.ext.isNone && d.dirs.isEmpty && !d.peers && !d.paired &&
          d.warned.unfused == 0 && d.warned.guardedUni == 0 do
        throw (IO.userError s!"Unexpected launch metadata in {name}")
      if let some line := d.body.find? (fun line => !recognized stream n line.2) then
        throw (IO.userError s!"Unexpected instruction in {name}: {reprStr line}")
      let atoms := d.body.countP (fun line => line.2 matches .atom ..)
      unless atoms == (if stream then 1 else 0) do
        throw (IO.userError s!"Unexpected atomic count in {name}")
      IO.println s!"Decoded module entry {name} ({d.body.length} lines)"

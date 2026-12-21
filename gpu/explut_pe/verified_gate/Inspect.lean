import VerifiedGate.Binding
open Lachesis.Front VerifiedGate

def main : IO Unit := do
  let bytes ← IO.FS.readBinFile "gate.ptx"
  unless bytes == source.toUTF8 do throw (IO.userError "changed source since Lean build")
  let .ok d := decodeKernelText source (some "explut_gate")
    | throw (IO.userError "named entry decode failed")
  unless same d do throw (IO.userError "kernel mismatch")
  IO.println s!"Decoded explut_gate from {bytes.size} bytes, {d.params.length} parameters, {d.body.length} instructions including implicit exit"

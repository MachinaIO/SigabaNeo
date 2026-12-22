import VerifiedGate.Transport
import VerifiedGate.Dispatch

/-! Execute the verified host path using a binary CUDA Driver API helper. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Read helpers wait for one complete fixed-width response. A truncated
reply is a transport error, never an empty protocol result. -/
private def incoming (out : IO.FS.Handle) (length : Nat) : IO ByteArray := do
  let mut buf := ByteArray.empty
  for _ in [:length] do
    if buf.size == length then break
    let block ← out.read (length - buf.size).toUSize
    if block.isEmpty then throw (IO.userError "truncated driver response")
    buf := buf ++ block
  unless buf.size == length do throw (IO.userError "wrong reply length")
  return buf

private def sendPacket (input output : IO.FS.Handle) (p : Packet) : IO Nat := do
  input.write (ByteArray.mk #[1] ++ request p)
  input.flush
  let result := unpackResponse (← incoming output 8)
  if result ≥ 64 then throw (IO.userError "driver returned a non-six-bit value")
  return result

def withDriver {α : Type} (path : System.FilePath)
    (f : (Packet → IO Nat) → IO α) : IO α := do
  let child ← IO.Process.spawn { cmd := path.toString, stdin := .piped, stdout := .piped }
  try
    child.stdin.write source.toUTF8
    child.stdin.flush
    let ready ← incoming child.stdout 1
    unless ready == ByteArray.mk #[1] do throw (IO.userError "wrong driver acknowledgment")
    let result ← f (sendPacket child.stdin child.stdout)
    child.stdin.write (ByteArray.mk #[0])
    child.stdin.flush
    let status ← child.wait
    if status != 0 then throw (IO.userError s!"driver exited with status {status}")
    return result
  catch e =>
    if (← child.tryWait).isNone then
      try child.kill catch _ => pure ()
      discard child.wait
    throw e

/-- The driver receives the literal PTX from Code.lean. No file path
selection or temporary PTX rewrite occurs at runtime. -/
def runStage (driver : System.FilePath) (img : ProgramImage) (x c : List Bool) :=
  withDriver driver fun send => img.runM send x c

def runPipeline (driver : System.FilePath) (b : Bundle) (i : _root_.ExpLUT.Inputs)
    (r : _root_.ExpLUT.Coins) :=
  withDriver driver fun send => pipeline send b i r

end VerifiedGate

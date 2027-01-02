import SigabaNeoStd.GPU.Checked

/-! Binary transport for the checked single-output runtime kernels.
One child owns a CUDA context for the entire session. It verifies the exact
PTX entry bytes at registration and checks each ABI call before submission.
The operating system, driver and transfers are outside the PTX semantics. -/
namespace SigabaNeo.Lattices.GPU.Runtime.CUDA
open SigabaNeo.Hardware
set_option autoImplicit false

private def receive (pipe : IO.FS.Handle) (size : ℕ) : IO ByteArray := do
  let mut result := ByteArray.emptyWithCapacity size
  while result.size < size do
    let chunk ← pipe.read (min (size-result.size) 1048576).toUSize
    if chunk.isEmpty then throw (IO.userError "short CUDA reply")
    result := result ++ chunk
  return result

private def register (input output : IO.FS.Handle) (image : Artifact) : IO Unit := do
  unless image.symbol.toList.all (fun c => c.isAlphanum || c == '_') do
    throw (IO.userError "invalid CUDA symbol")
  input.putStrLn s!"image {image.symbol} {image.payload.size}"
  input.write image.payload
  input.flush
  unless (← output.getLine) == "ok\n" do
    throw (IO.userError s!"CUDA rejected {image.symbol}")

private def transport (input output : IO.FS.Handle) (images : List Artifact) : Transport IO where
  submit k x tape := do
    let call := k.call x
    let setup := call.launch
    unless images.contains k.image && tape.isEmpty && k.coinBytes == 0 &&
        call.scratchBytes == 0 && setup.sharedBytes == 0 && !setup.cooperative &&
        setup.gridY == 1 && setup.gridZ == 1 && setup.blockY == 1 && setup.blockZ == 1 do
      throw (IO.userError s!"unsupported CUDA call to {k.image.symbol}")
    let args := List.ofFn call.inputs
    let out := call.outputBytes 0
    let fields := [toString setup.gridX,toString setup.blockX,toString out,toString args.length] ++
      (args.map fun b => toString b.size) ++ call.params.map toString
    input.putStrLn s!"run {k.image.symbol} {String.intercalate " " fields}"
    for arg in args do input.write arg
    input.flush
    receive output out

/-- Run a sequence of plans on one CUDA device. The driver script can be
taken from either the source tree or the exported runtime package. -/
def withDevice {α : Type} (images : List Artifact) (work : Transport IO → IO α)
    (device : ℕ := 0) (driver := "SigabaNeoStd/Lattices/GPU/cuda/gpu_driver.py") : IO α := do
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #["-B",driver,"--serve",toString device]
    stdin := .piped
    stdout := .piped }
  try
    for image in images do register child.stdin child.stdout image
    let result ← work (transport child.stdin child.stdout images)
    child.stdin.putStrLn "end"
    child.stdin.flush
    let status ← child.wait
    unless status == 0 do throw (IO.userError s!"CUDA process exited with status {status}")
    return result
  catch e =>
    if (← child.tryWait).isNone then
      try child.kill catch _ => pure ()
      discard child.wait
    throw e

end SigabaNeo.Lattices.GPU.Runtime.CUDA

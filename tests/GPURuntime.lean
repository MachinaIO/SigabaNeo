import PE.ExpLUT.GPU
import SigabaNeoStd.Circuit.Ops.Frame
import SigabaNeoStd.Lattices.GPU.Runtime.CUDA

/-! Exercise the very same service and byte decoder as the submission.
The default transport interprets each kernel. Pass --cuda to use hardware. -/
namespace SigabaNeo.Tests.GPURuntime
open SigabaNeo.Hardware SigabaNeo.Circuit SigabaNeo.Circuit.Staged
open AdvancedCryptography.ExpLUT.GPU (images service)
set_option autoImplicit false

private def bits (n : ℕ) := (List.range n).map fun i => Nat.testBit (i*317+129) (i%9)

private def compare (bus : Transport IO) (name : String) (ps : List ℕ) (xs : Ports)
    (cs : Option (List Bool) := none) (known : Option Ports := none) : IO Unit := do
  let some info := service.find name | throw (IO.userError s!"unknown component {name}")
  let count := info.component.randAt ps
  let tape := cs.getD (bits count)
  unless tape.length = count do throw (IO.userError s!"wrong tape length for {name}")
  let want := info.component.meaning ps xs tape
  let got ← (service.invoke ⟨name,ps,xs,tape⟩).run bus
  unless got == want && known.all (· == got) do
    throw (IO.userError s!"{name} {ps} produced {got}, expected {known.getD want}")

private def gaussian (bus : Transport IO) : IO Unit := do
  -- For X = 1, every proposal occupies 28 bits. An initial successful triple
  -- followed by a tie rejects. The other two proposals return 1 and -1.
  let pad := List.replicate 24 false
  let fail := [false,true,false,false] ++ pad
  let pos := [false,false,false,true] ++ pad
  let neg := [true,false,false,false] ++ pad
  let tape := (pos :: List.replicate 7 neg) ++ [fail,neg] ++
    List.replicate 6 pos ++ List.replicate 8 fail
  compare bus "SampleGaussian" [1,3,17,1] [] (some tape.flatten) (some [[1,131070,0]])
  compare bus "SampleGaussian" [1,2,67,2] []
  compare bus "SampleGaussian" [2,1,65,0] [] (some []) (some [[0,0]])

/-- This input spans three long, disjoint coefficient tapes. A leading
zero threshold forces a first-round acceptance. Put the nonzero magnitude
in the final low bit, outside the acceptance threshold. -/
private def longTape (bus : Transport IO) : IO Unit := do
  let args := [1,3,67,3]
  let width := RingOps.SampleGaussian.randAt args / 3
  let pos := List.replicate 15 false ++ [true] ++ List.replicate (width-16) false
  let neg := true :: List.replicate (width-1) false
  let tape := pos ++ neg ++ List.replicate width false
  let out ← (service.invoke ⟨"SampleGaussian",args,[],tape⟩).run bus
  unless out == [[1,2^67-2,0]] do throw (IO.userError "incorrect Gaussian coefficient stride")

/-- An external draw controls an internal two-word mask. Its high bit is
used by a subsequent oracle request. An incorrect readback changes the
request and the final answer. -/
private def interactive : Commands 1 (List Bool) :=
  .liftBind (.inr (.inl 1)) fun bit =>
  .liftBind (.inl ⟨"Mask",[1,65],[[(show Fin 2 from bit).val],[2^64+1]],[]⟩) fun result =>
  let a := (show Ports from result).headD [] |>.headD 0
  .liftBind (.inr (.inr (0,[a.testBit 64]))) fun reply =>
  .pure (a.testBit 0 :: (show List Bool from reply))

private def interaction (bus : Transport IO) : IO Unit := do
  for b in [false,true] do
    let oracleBits := [!b,false]
    let requests : List (Circuit.Event 1) :=
      [.inr (.inl 1),.inr (.inr (0,[b])),.inl (b :: oracleBits)]
    let replies := [[b],oracleBits]
    for (expected,idx) in requests.zipIdx do
      let code ← (service.dispatch interactive (replies.take idx)).run bus
      unless code == eventCode expected do throw (IO.userError "incorrect staged response")
    let remaining ← IO.mkRef replies
    let result ← service.runIO bus (ops := 1) (fun _ => throw (IO.userError "unexpected tape"))
      (fun q => do
      let x :: xs ← remaining.get | throw (IO.userError "unexpected external request")
      remaining.set xs
      pure (answer q x)) (Cslib.OracleComp.liftRight interactive)
    unless result == b :: oracleBits && (← remaining.get).isEmpty do
      throw (IO.userError "incorrect single-pass interaction")

private def sampler (outs : List Ref) : Packed 0 (Option Store) :=
  let impl : Implementation := {
    name := "sample"
    buffers := [⟨"out",3,8⟩]
    algorithms := [] }
  (SigabaNeo.Circuit.Staged.call impl 0 RingOps.SampleBit [3,1,8] [] outs
    (fun _ => 0) [("out",#[0,0,0])]).run

private def packedDraws (bus : Transport IO) : IO Unit := do
  let requests ← IO.mkRef []
  let out ← service.runIO bus (fun n => do
    requests.modify (n :: ·)
    pure [true,false,true]) (fun _ => throw (IO.userError "unexpected query"))
      (sampler [{buf := "out"}])
  unless (← requests.get) == [3] && out == some [("out",#[1,0,1])] do
    throw (IO.userError "component did not receive its full tape in order")
  for wrong in [[],[true,false],[false,true,false,true]] do
    let aborted ← try
      discard <| service.runIO bus (fun _ => pure wrong)
        (fun _ => throw (IO.userError "unexpected query")) (sampler [{buf := "out"}])
      pure false
    catch e => pure (e.toString.startsWith "expected 3 random bits")
    unless aborted do throw (IO.userError "wrong tape length was accepted")
  let invalid ← service.runIO bus (fun _ => throw (IO.userError "drew before checking arity"))
      (fun _ => throw (IO.userError "unexpected query")) (sampler [])
  unless invalid.isNone do throw (IO.userError "invalid component arity was accepted")

private def framing (bus : Transport IO) : IO Unit := do
  let impl : Implementation := {
    name := "frame"
    buffers := [⟨"in",2,1⟩,⟨"out",5,1⟩]
    algorithms := [⟨"main",["in"],["out"],
      .call ⟨Ops.Frame,Ops.Frame.tm⟩ [2] [{buf := "in"}] [{buf := "out"}]⟩] }
  let program : Program 0 := ⟨impl,"main",0⟩
  let got ← service.runIO bus (fun _ => throw (IO.userError "unexpected tape"))
    (fun _ => throw (IO.userError "unexpected query")) (interact program [false,true])
  unless got == [true,false,true,true,false] do throw (IO.userError "invalid framed response")

private def events (bus : Transport IO) : IO Unit := do
  let bs := bits 117 ++ List.replicate 129 false
  for e in ([.inl [],.inl bs,.inr (.inl 1),.inr (.inl (2^102+7)),
      .inr (.inr (⟨10,by decide⟩,bs))] : List (Circuit.Event 11)) do
    let actual ← (service.emitter.emit e).run bus
    unless actual == eventCode e do throw (IO.userError "incorrect event fields")

/-- Test the interpreter and byte interface independently of the lattice examples. -/
def protocol (bus : Transport IO) : IO Unit := do
  events bus
  interaction bus
  packedDraws bus
  framing bus

def exercise (transport : Transport IO) : IO Unit := do
  let calls ← IO.mkRef ([] : List String)
  let bus : Transport IO := {submit := fun k x b => do
    calls.modify (k.image.symbol :: ·)
    transport.submit k x b}
  for w in [1,16,31,32,63,64,65,129,257] do
    let q := 2^w-1
    let x := [q,q-1,0,1,q-1,1]
    let y := [q-1,1,0,q,q-1,0]
    compare bus "RAdd" [2,3,w] [x,y]
    compare bus "RSub" [2,3,w] [x,y]
    compare bus "Mask" [6,w] [[w%2],x]
    compare bus "Decode" [3,w] [x.take 3]
    compare bus "EncBit" [3,w] [[1]]
  -- Two independent output rows and two inner products. Odd degree,
  -- large carries and a negacyclic wrap test the packing of both axes.
  let q := 2^67-1
  let x := [q-1,1,2,3,q-3,5]
  let y := [1,0,1,q-2,0,0,0,1,0,1,1,q-5]
  let before := (← calls.get).length
  compare bus "MatMulT" [2,2,2,3,67] [x ++ x.reverse,y]
  unless (← calls.get).length == before+1 do
    throw (IO.userError "small matrix product failed to batch its four entries")
  compare bus "VecMat" [2,2,3,67] [x,y]
  compare bus "MatMulT" [1,1,1,2,65] [[0,1],[0,1]] none (some [[2^65-2,0]])
  compare bus "MatMulT" [1,0,1,2,17] [[],[]] none (some [[0,0]])
  compare bus "ScaleG" [1,3,5] [[1,2,3],[5,4,3,2,1,0]]
  compare bus "GInvT" [1,3,5] [[1,2,3,4,5,6]]
  compare bus "GDec" [2,3,5] [[0,31,27,16,1,3]]
  compare bus "Aut" [1,8,6,4,1,1] [List.range 8]
  compare bus "MonoMul" [3,67,4,1] [[3]] none (some [[2^67-2,0,0]])
  for mode in [0,1] do
    compare bus "LutCoefs" [2,9,1,1] [[0,1],[mode]]
  compare bus "SampleU" [1,3,71] []
  compare bus "SampleBit" [4,2,23] []
  compare bus "SampleFlood" [1,3,65,139] []
  compare bus "SampleCBD" [1,3,71,97] []
  gaussian bus
  let start := (← calls.get).length
  longTape bus
  unless (← calls.get).length == start+1 do
    throw (IO.userError "Gaussian sampling continued after all first proposals succeeded")
  compare bus "TableParse" [1,2,1,2,2] [[1,1],[2]]
  compare bus "Const" [4,20] []
  compare bus "Frame" [2] [[1,0]]
  compare bus "Field" [5,3,1,0,2,1] [[1,1,1,0,0],[5]]
  compare bus "Pack" [2,2] [[1,1,0,1]]
  compare bus "Unpack" [2,2] [[3,1]]
  compare bus "RotBlocks" [2,2,4,1,0] [[1,2,3,4]]
  protocol bus
  let trace ← calls.get
  unless (images.map (·.symbol)).all trace.contains do throw (IO.userError "unused GPU entry")
  IO.println s!"ExpLUT component and event tests passed, {trace.length} launches on {images.length} entries"

end SigabaNeo.Tests.GPURuntime

open SigabaNeo.Tests.GPURuntime

def main (args : List String) : IO Unit := do
  match args with
  | [] => exercise (.model IO)
  | ["--protocol"] => protocol (.model IO)
  | ["--cuda"] =>
    SigabaNeo.Lattices.GPU.Runtime.CUDA.withDevice AdvancedCryptography.ExpLUT.GPU.images exercise
  | ["--cuda",driver] =>
    SigabaNeo.Lattices.GPU.Runtime.CUDA.withDevice AdvancedCryptography.ExpLUT.GPU.images exercise
      (driver := driver)
  | _ => throw (IO.userError "usage: GPURuntime.lean [--protocol | --cuda [DRIVER]]")

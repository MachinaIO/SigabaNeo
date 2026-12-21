import VerifiedGate.Entropy
import PE.ExpLUT.Practical.CircuitSecretDraw

open VerifiedGate
open AdvancedEncryption.ExpLUT.Practical.CoinLoader.Gates

def ensure (h : Bool) (msg : String) : IO Unit := do
  unless h do throw (IO.userError msg)

def positions (send : Packet → IO Nat) : IO Unit := do
  let mut count := 0
  for index in [:18] do
    for v in [:64] do
      let top := v * 64^(index%9)
      let inv := (2^54-1) - top
      let p : Packet := ⟨index / 9, (index % 9) / 3, index % 3,
        if index < 9 then top else inv, if index < 9 then inv else top⟩
      let y ← send p
      ensure (y == v && y == p.answer) s!"gate position {index} expected {v}, got {y}"
      count := count + 1
  IO.println s!"Driver checked {count} packed entries"

def fixed : List (Gate 2) :=
  [⟨0, fun _ x _ => { acc := x.getD false, consume := true, write := some x }⟩,
   ⟨1, fun b x y => { acc := b, consume := true, emit := if y == x then some b else some (!b) }⟩,
   ⟨0, fun b x y => { acc := b, write := some none, emit := if x.isSome then x else y }⟩,
   ⟨0, fun _ _ y => { acc := true, emit := some y.isNone }⟩]

def testPipeline (send : Packet → IO Nat) : IO Unit := do
  let img : ProgramImage := ⟨2,fixed.map compileGate⟩
  let inputs : ExpLUT.Inputs := ⟨[true,false],id,(·.reverse),fun a k c => a ++ k ++ c⟩
  let tape : ExpLUT.Coins := ⟨[false,false],[false,true],[true,true]⟩
  let result ← pipeline send ⟨img,img,img,img⟩ inputs tape
  let ref := ExpLUT.protocol (fun _ => interpret img.cells img.code) inputs tape
  ensure (result.setup == ref.setup && result.keyGen == ref.keyGen &&
    result.enc == ref.enc && result.dec == ref.dec) "pipeline mismatch"
  let emptyResult ← streamM send 0 [] [] []
  ensure emptyResult.isEmpty "empty program emitted a value"
  IO.println "Driver checked four dependent stages and the empty program"

def testBytes (send : Packet → IO Nat) : IO Unit := do
  let read (i : Fin 8) : Gate 8 := ⟨i, fun b _ c => { acc := b, emit := c }⟩
  let img : ProgramImage := ⟨8,[compileGate (read 0),compileGate (read 7)]⟩
  let copy : Gate 1 := ⟨0,fun b x _ => { acc := b, emit := x }⟩
  let B : Bundle := ⟨img,img,img,⟨1,[compileGate copy]⟩⟩
  let inputs : ExpLUT.Inputs := ⟨[], id, id, fun _ k _ => k⟩
  let d : Entropy.Budget := ⟨8,8,8⟩
  let calls ← IO.mkRef 0
  let counted := fun p => do
    calls.modify (·+1)
    send p
  let small ← Entropy.process counted d B inputs (ByteArray.mk #[128,1])
  let large ← Entropy.process counted d B inputs (ByteArray.mk #[128,1,255,0])
  ensure (small.isNone && large.isNone && (← calls.get) == 0) "malformed byte tape issued a packet"
  let raw := ByteArray.mk #[128,1,255]
  let some t ← Entropy.process counted d B inputs raw
    | throw (IO.userError "valid byte tape was refused")
  ensure (t.setup == [true,false] && t.keyGen == [false,true] &&
    t.enc == [true,true] && t.dec == [false] && (← calls.get) == 7)
    "wrong bit order, stage boundaries or decode input"
  IO.FS.withFile "gate.ptx" .read fun h => do
    ensure ((← Entropy.readExact h 0).isEmpty) "zero-byte request consumed bytes"
    ensure ((← Entropy.readExact h 8) == ".version".toUTF8) "external source read mismatch"
    let rejected ← try
      discard (Entropy.readExact h source.toUTF8.size)
      pure false
    catch _ => pure true
    ensure rejected "short external source was padded"
  IO.println "Driver checked MSB tapes, stage boundaries and invalid lengths"

def testTrials (send : Packet → IO Nat) : IO Unit := do
  let read : Gate 1 := ⟨0,fun b _ c => { acc := b, emit := c }⟩
  let img : ProgramImage := ⟨1,[compileGate read]⟩
  let B : Bundle := ⟨img,img,img,img⟩
  let inputs : ExpLUT.Inputs := ⟨[],id,id,fun _ _ _ => []⟩
  let a : ExpLUT.Coins := ⟨[true],[],[false]⟩
  let b : ExpLUT.Coins := ⟨[false],[true],[false]⟩
  let c : ExpLUT.Coins := ⟨[true],[false],[true]⟩
  let calls ← IO.mkRef 0
  let counted := fun p => do
    calls.modify (·+1)
    send p
  let clipped ← retryM counted B inputs [a,b,c]
  ensure (clipped == some ([false],[true],[false],[]) && (← calls.get) == 8)
    "trial did not stop at the first upstream success"
  let exhausted ← retryM counted B inputs [a,a]
  ensure (exhausted.isNone && (← calls.get) == 16) "wrong exhaustion behavior"
  let noneYet ← retryM counted B inputs []
  ensure (noneYet.isNone && (← calls.get) == 16) "empty trial launched a kernel"
  IO.println "Driver checked restart, first success, exhaustion and zero trials"

def trialImage : ProgramImage := packStage (ExpLUTSaved.Secret.circuit 1 0)

def testSecret (send : Packet → IO Nat) : IO Unit := do
  let zeros := List.replicate 8192 false
  let last := List.replicate 8191 false ++ [true]
  let two := List.replicate 62 false ++ [true,false] ++ List.replicate 8128 true
  let three := List.replicate 62 false ++ [true,true] ++ List.replicate 8128 false
  for (coins,bits) in [(zeros,[true,true]),(last,[false,true]),
      (two,[true,false]),(three,[false,false])] do
    let ref := (ExpLUTSaved.Secret.stage 1 0).eval [] coins
    let y ← trialImage.runM send [] coins
    ensure (y == bits && ref == bits) s!"secret draw expected {bits}, specified {ref}, got {y}"
  IO.println s!"Ternary circuit: 4 tapes x {trialImage.code.length} gates, residues 0/1/2 and abort"

def main (args : List String) : IO Unit := do
  let [exe] := args | throw (IO.userError "usage: DriverChecks.lean DRIVER")
  withDriver exe fun send => do
    positions send
    testPipeline send
    testBytes send
    testTrials send
    testSecret send

import VerifiedGate.FileDriver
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

namespace Files
open AdvancedEncryption.ExpLUT.Practical.Correctness
open ExpLUTSaved.Uniform Assembler

-- A small arithmetic example in exactly the assembler format. Each of
-- the first three stages combines a word bit with the preceding input.
def draw : Dump := ⟨8,10,[.start,.copy 8,.check 9,.load ⟨0,none⟩,
  .combine ⟨8,none⟩ ⟨false,true,true,false⟩,.save 10,.guard ⟨9,none⟩,.emit ⟨10,none⟩]⟩

def last : Dump := ⟨0,3,[.start,.copy 0,.copy 1,.check 2,.load ⟨0,none⟩,
  .combine ⟨1,none⟩ ⟨false,true,true,false⟩,.save 3,.guard ⟨2,none⟩,.emit ⟨3,none⟩]⟩

def specs : Listing.Files
  | .dec => last.bits
  | _ => draw.bits

def names (d : System.FilePath) : StageId → System.FilePath
  | .setup => d / "setup.bin"
  | .keyGen => d / "key.bin"
  | .enc => d / "enc.bin"
  | .dec => d / "dec.bin"

def inputs : ExpLUT.Inputs := ⟨[false],id,id,fun _ k t => k ++ t⟩

def replaceSetup (x : ByteArray) : Listing.Media
  | .setup => x
  | j => Listing.put specs j

def check (send : Packet → IO Nat) (exe : System.FilePath) : IO Unit := do
  IO.FS.withTempDir fun dir => do
    let files := Listing.put specs
    for j in [StageId.setup,.keyGen,.enc,.dec] do
      IO.FS.writeBinFile (names dir j) (files j)
    let actual ← FileDriver.readFiles (names dir)
    ensure (Listing.same actual files) "program file I/O changed a byte"
    let calls ← IO.mkRef 0
    let counted := fun p => do
      calls.modify (·+1)
      send p
    let raw := ByteArray.mk #[128,1,255]
    let malformed := replaceSetup (ByteArray.mk #[2] ++ files .setup)
    let clipped := replaceSetup ((files .setup).extract 0 2)
    let trailing := replaceSetup (files .setup ++ ByteArray.mk #[1])
    let noisy := Listing.put (fun _ => draw.bits)
    for image in [malformed,clipped,trailing,noisy] do
      let invalid ← FileDriver.process counted image inputs raw
      ensure invalid.isNone "invalid program accepted"
    for t in [ByteArray.mk #[1,2],ByteArray.mk #[1,2,3,4]] do
      ensure (← FileDriver.process counted actual inputs t).isNone "invalid entropy length"
    ensure ((← calls.get) == 0) "invalid input issued a packet"
    for a in [false,true] do
      for k in [false,true] do
        for e in [false,true] do
          let coin := fun (b : Bool) => if b then (128 : UInt8) else 127
          let tape := ByteArray.mk #[coin a,coin k,coin e]
          let some z ← FileDriver.process counted actual inputs tape
            | throw (IO.userError "canonical file set rejected")
          ensure (z.setup == [a] && z.keyGen == [a != k] &&
              z.enc == [a != e] && z.dec == [k != e]) "file-dependent outputs"
    ensure ((← calls.get) == 8 * 33) "wrong number of serialized gates"
    let some z ← FileDriver.run exe (names dir) inputs raw
      | throw (IO.userError "file-based driver rejected valid input")
    ensure (z.dec == [true]) "file-based driver returned wrong result"
    IO.println "Driver checked 4 program files, 8 dependent traces, 6 rejections and disk replay"

end Files

def main (args : List String) : IO Unit := do
  let [exe] := args | throw (IO.userError "usage: DriverChecks.lean DRIVER")
  withDriver exe fun send => do
    positions send
    testPipeline send
    testBytes send
    testTrials send
    Files.check send exe
    testSecret send

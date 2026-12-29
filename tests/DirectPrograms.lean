import SigabaNeoStd.Circuit.Direct.Codec
import SigabaNeoStd.Tests.Submission.Schoolbook
import SigabaNeoStd.Tests.Submission.Transform
import SigabaNeoStd.Circuit.Direct.Assemble
import SigabaNeoStd.Circuit.Direct.Correct
import SigabaNeoStd.Circuit.Examples.PolyMulDirect
import SigabaNeoStd.Circuit.Examples.Compose
import SigabaNeoStd.Lattices.PKE.Regev.Circuit

namespace SigabaNeo.Tests.DirectPrograms
open SigabaNeo.Circuit Examples SigabaNeo.Lattices.PKE.Regev

def compareProgram (g : Implementation) (k : Nat) (alg : String) (args : List (Array Nat))
    (coins : List Bool) (allowFailure := false) : IO Unit := do
  let oracle : Handler Run := {
    coins := Run.coins
    oracle := fun name ins outs => do
      guardM (name == "0")
      let v := Program.wordOf ins
      return outs.map fun (n,w) =>
        (List.range n).map fun i => (i+v.length+Program.ofBitsBE v+3)%2^w
  }
  let actual := Direct.run oracle g k alg args Direct.library coins
  let expected := g.run k oracle alg args coins
  unless actual == expected && (allowFailure || actual.isSome) do
    throw (IO.userError s!"{g.name}.{alg} mismatch or failed on valid input")
  if let .error msg := Direct.costs g k then throw (IO.userError msg)

def compareAll : IO Unit := do
  compareProgram advQ 1 "f" [#[5]] []
  compareProgram adv 0 "f" [#[72]] []
  compareProgram PolyMul.schoolbook 1 "Mul" [#[2,3],#[0,4],#[7]] []
  compareProgram PolyMul.schoolbook 1 "Mul" [#[2,3],#[0,7],#[7]] [] true
  compareProgram PolyMul.ntt 1 "Mul" [#[2,3],#[0,4],#[7],#[1,2],#[3,1],#[2],#[4]] []
  for a in regev.algorithms do
    let ins := (Program.shapes regev 0 a.inputs).map fun (n,w) =>
      ((List.range n).map fun i => i%3%2^w).toArray
    compareProgram regev 0 a.name ins ((List.range 2048).map fun i => i%3 == 0)

#eval compareAll

open Direct Direct.Block

def checkNet (g : Implementation) (k : Nat) (alg : String) (n m input expected : Nat)
    (ports : List PortMap) : IO Unit := do
  let some a := g.algorithm? alg | throw (IO.userError "missing test algorithm")
  let .ok p := assemble ⟨g,k,g.sizeEnv k,library⟩ a | throw (IO.userError "assembly failed")
  unless p.n == n && p.m == m && p.ports == ports do
    throw (IO.userError s!"{g.name}: bad interface {p.n} {p.m} {repr p.ports}")
  let x := BitVec.ofNat p.n input
  let y := (p.net.eval x).toNat
  unless y == expected && p.net.schedule.count == p.block.work do
    throw (IO.userError s!"{g.name}: got {y}, expected {expected}")

def mixed : Implementation where
  name := "sample, gather, select"
  buffers := [⟨"a",3,3⟩,⟨"i",1,2⟩,⟨"r",1,3⟩,⟨"v",1,3⟩,⟨"y",1,3⟩]
  algorithms := [{
    name := "mix", inputs := ["a","i"], outputs := ["y"],
    body := .seq [
      .call ⟨Ops.Uniform,Ops.Uniform.tm⟩ [1,3] [] [{buf := "r"}],
      .gather {buf := "v"} "a" {buf := "i"},
      .select {buf := "y"} {buf := "i"} {buf := "v"} {buf := "r"}]}]

-- A nonzero high index bit must suffice. Invalid index 3 suppresses the validity flag.
#eval checkNet mixed 0 "mix" 14 4 (1+2*8+3*64+2*512+2048) 11 [.coins 11 3,.valid 3]
#eval checkNet mixed 0 "mix" 14 4 (1+2*8+3*64+2048) 12 [.coins 11 3,.valid 3]
#eval checkNet mixed 0 "mix" 14 4 (1+2*8+3*64+3*512+2048) 0 [.coins 11 3,.valid 3]
#eval compareProgram mixed 0 "mix" [#[1,2,3],#[2]] [true,false,false,true]
#eval compareProgram mixed 0 "mix" [#[1,2,3],#[3]] [true,false,false,true] true

#eval checkNet adv 1 "f" 8 8 197 197 []
-- The request is the original byte. The first output is the supplied reply.
#eval checkNet advQ 1 "f" 16 16 (197+4*256) (4+197*256) [.oracle "0" 8 8 8 8]
-- (2+3X) 4X = 2+X mod (X²+1, 7). Each of the six calls also returns a flag.
#eval checkNet PolyMul.schoolbook 1 "Mul" 40 22 (2+3*256+4*256^3+7*256^4)
  (2+256+63*65536) ((List.range 6).map fun i => .valid (16+i))

#guard ((add 8).toNet 16 9).eval 65535 = 510
#guard ((mul 3 6).toNet 6 6).eval 63 = 49
#guard ((mux 4).toNet 9 4).eval 27 = 13
#guard ((mulMod 3).toNet 9 3).eval (7*64+4*8+6) = 3
#guard ((field 8 4 2 1 2 1).toNet 12 7).schedule.count = 2044

-- Dynamic stopping cannot be billed as if all rounds ran.
#guard (Direct.count ⟨adv,0,adv.sizeEnv 0,Direct.library⟩
  (.until "i" 2 {buf := "x"} (.seq []))).toOption.isNone

-- Pattern matching the display name of a missing block cannot give a free circuit.
#guard (Direct.library "Unknown" []).isNone

open SigabaNeo.Circuit.Direct.Compiler

-- Check the actual installed circuits for every framed length.
open SigabaNeo.DSL.Tests SigabaNeo.Tests.Submission in
example (k n : Nat) (a : AnyProduct.Alg) :
    (Schoolbook.data.controllers k a).gates n =
      (generate (coinValue 0) PolyMul.schoolbook k (AnyProduct.sig a).name n).render.work :=
  driver_gates _ _ _ _ _

open SigabaNeo.DSL.Tests SigabaNeo.Tests.Submission in
example (k n : Nat) (a : AnyProduct.Alg) :
    (Transform.data.controllers k a).gates n =
      (generate (coinValue 0) PolyMul.ntt k (AnyProduct.sig a).name n).render.work :=
  driver_gates _ _ _ _ _

-- Sample two independent words. The selector reads the original input
-- after the draws, so the input and both segments of the reply tape matter.
def chooseSample : Implementation where
  name := "two draws"
  buffers := [⟨"s",1,1⟩,⟨"a",1,2⟩,⟨"b",1,2⟩,⟨"y",1,2⟩]
  algorithms := [{
    name := "pick", inputs := ["s"], outputs := ["y"],
    body := .seq [
      .call ⟨Ops.Uniform,Ops.Uniform.tm⟩ [1,2] [] [{buf := "a"}],
      .call ⟨Ops.Uniform,Ops.Uniform.tm⟩ [1,2] [] [{buf := "b"}],
      .select {buf := "y"} {buf := "s"} {buf := "a"} {buf := "b"}]}]

theorem choose_supported : SupportedProgram chooseSample := by
  simp only [SupportedProgram,Subprograms,chooseSample,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq,IsEmpty.forall_iff,Supported,SupportedList,and_true]
  exact ⟨fun _ => trivial,kernel_uniform,kernel_uniform⟩

example : ((driver (coinValue 0) chooseSample 0 "pick").controller (ops:=0)).Implements
    ⟨chooseSample,"pick",0⟩ :=
  driver_correct _ choose_supported _ _

def samplePrefixes : IO Unit := do
  let answers := [false,true,true,false]
  for flip in [false,true] do
    let d := driver flip chooseSample 0 "pick"
    for selectFirst in [true,false] do
      for n in [:5] do
        let history := [selectFirst] :: (answers.take n).map fun b => [b ^^ flip]
        let out := if selectFirst then answers.take 2 else answers.drop 2
        let e : Event 0 := if n < 4 then .inr (.inl 1) else .inl out
        let actual := (d.controller (ops:=0)).read history
        unless actual == eventCode e do
          throw <| IO.userError s!"Unexpected sample event at prefix {n}, got {actual}"

#eval samplePrefixes

-- Fix the gate count at a transcript length too large for input enumeration.
#guard (generate false chooseSample 0 "pick" 255).render.work == 74938

-- Feed distinct words to each input of the same compiler used by the
-- controllers. Exercise successful computations as well as early rejection.
def checkProduct (g : Implementation) (args : List (Array Nat))
    (expected : Option (List Nat)) : IO Unit := do
  let some a := g.algorithm? "Mul" | throw (IO.userError "missing Mul")
  let rows : List Row := args.map fun z => ⟨z.size,8,fun j => literal (z[j]?.getD 0)⟩
  let p := start g 1 a rows (cursor 0)
  let out := p.logic.evaluate (fun _ => false)
  unless p.logic.work > 0 && !out.read 1 && out.read 0 == expected.isNone do
    throw (IO.userError s!"{g.name} status")
  if let some xs := expected then
    let code := wordCode (Ops.unchunk 8 xs)
    unless p.capacity == 16 do throw (IO.userError s!"{g.name} output width")
    for i in [:17] do
      unless out.read (2+i) == code.testBit i do
        throw (IO.userError s!"{g.name} output bit {i}")

def products : IO Unit := do
  let a := [2,3]
  let b := [0,4]
  let xs := [a.toArray,b.toArray]
  let expected := some (PolyMul.reference 5 a b)
  checkProduct PolyMul.schoolbook (xs ++ [#[5]]) expected
  checkProduct PolyMul.ntt (xs ++ PolyMul.tables 1 5 2) expected
  checkProduct PolyMul.schoolbook (xs ++ [#[4]]) none
  checkProduct PolyMul.ntt (xs ++ [#[0],#[1,2],#[3,1],#[2],#[4]]) none

#eval products

end SigabaNeo.Tests.DirectPrograms

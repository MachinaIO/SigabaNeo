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
open Direct Direct.Block Direct.Compiler

def compareProgram (g : Implementation) (k : Nat) (alg : String) (args : List (Array Nat))
    (coins : List Bool) (allowFailure := false) (family : Family := standard) : IO Unit := do
  let oracle : Handler Run := {
    coins := Run.coins
    oracle := fun name ins outs => do
      guardM (name == "0")
      let v := Program.wordOf ins
      return outs.map fun (n,w) =>
        (List.range n).map fun i => (i+v.length+Program.ofBitsBE v+3)%2^w
  }
  let actual := (family g k alg).run g k oracle alg args coins
  let expected := g.run k oracle alg args coins
  unless actual == expected && (allowFailure || actual.isSome) do
    throw (IO.userError s!"{g.name}.{alg} mismatch or failed on valid input")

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

def checkNet (g : Implementation) (k : Nat) (alg : String) (n m input expected : Nat)
    (ports : List PortMap) (family : Family := standard) : IO Unit := do
  let some a := g.algorithm? alg | throw (IO.userError "missing test algorithm")
  let .ok p := assemble g k a (family g k alg) | throw (IO.userError "assembly failed")
  unless p.n == n && p.m == m && p.ports == ports do
    throw (IO.userError s!"{g.name}: bad interface {p.n} {p.m} {repr p.ports}")
  let x := BitVec.ofNat p.n input
  let y := (p.net.eval x).toNat
  unless y == expected && p.net.schedule.count == (family g k alg).work do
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

-- The standard compiler deliberately has no generic gather theorem.
-- Exercise the physical gather block explicitly, including its rejection wire.
def mixedFamily : Family := fun g k _ =>
  let e := g.sizeEnv k
  .seq (.one (.logic e e [] [⟨"sample",1,3⟩] [] [{buf := "r"}] 3 ⟨reverseWords 3,none⟩))
    (.seq (.one (.logic e e [⟨"index",1,2⟩,⟨"data",3,3⟩] [⟨"word",1,3⟩]
      [{buf := "i"},{buf := "a"}] [{buf := "v"}] 0 (Direct.gather 3 3 2)))
      (.one (.select e {buf := "y"} {buf := "i"} {buf := "v"} {buf := "r"} 3 (probe 2) (mux 3))))

-- A nonzero high index bit must suffice. Invalid index 3 suppresses the validity flag.
#eval checkNet mixed 0 "mix" 14 4 (1+2*8+3*64+2*512+2048) 11 [.coins 11 3,.valid 3] mixedFamily
#eval checkNet mixed 0 "mix" 14 4 (1+2*8+3*64+2048) 12 [.coins 11 3,.valid 3] mixedFamily
#eval checkNet mixed 0 "mix" 14 4 (1+2*8+3*64+3*512+2048) 0 [.coins 11 3,.valid 3] mixedFamily
#eval compareProgram mixed 0 "mix" [#[1,2,3],#[2]] [true,false,false,true] false mixedFamily
#eval compareProgram mixed 0 "mix" [#[1,2,3],#[3]] [true,false,false,true] true mixedFamily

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

-- No circuit can be certified by the standard theorem for unsupported syntax.
#guard !(wired adv (.until "i" 2 {buf := "x"} (.seq [])))
#guard !wiredProgram mixed
#guard (Direct.library "Unknown" []).isNone

open SigabaNeo.Tests.Submission in
example (k : Nat) :
    (Schoolbook.data.network k "Mul").work =
      ((standard PolyMul.schoolbook k "Mul").phases.map Phase.work).sum :=
  Plan.work_exact _

open SigabaNeo.Tests.Submission in
example (k : Nat) :
    (Transform.data.network k "Mul").work =
      ((standard PolyMul.ntt k "Mul").phases.map Phase.work).sum :=
  Plan.work_exact _

-- Two independent draws followed by one two-bit selector.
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

example (k : Nat) :
    (standard chooseSample k "pick").Implements (ops := 0) ⟨chooseSample,"pick",k⟩ :=
  standard_correct _ choose_supported (by decide) _ _

def localOnly : Handler Run := ⟨Run.coins,fun _ _ _ => failure⟩

def pick (s : Nat) (cs : List Bool) :=
  (standard chooseSample 0 "pick").run chooseSample 0 localOnly "pick" [#[s]] cs

#guard pick 1 [false,true,true,false,true] == some ([#[1]],[true])
#guard pick 0 [false,true,true,false,true] == some ([#[2]],[true])
#guard (pick 1 [true,false,true]).isNone
#guard (pick 2 [false,true,true,false]).isNone
#guard (standard chooseSample 0 "pick").work == 8
#guard (standard chooseSample 128 "pick").work == 8
#eval checkNet chooseSample 0 "pick" 5 2 13 1 [.coins 1 2,.coins 3 2]
#eval checkNet chooseSample 0 "pick" 5 2 12 2 [.coins 1 2,.coins 3 2]

-- Record the sizes of the draws even if the computation later rejects.
abbrev Audit := OptionT (StateM (List Nat))
def recordDraws : Handler Audit where
  coins n := do
    modify (· ++ [n])
    return List.replicate n true
  oracle _ _ _ := failure

def audit (p : Plan) : Option (List (Array Nat)) × List Nat :=
  (p.run chooseSample 0 recordDraws "pick" [#[1]]).run []

def rejectBeforeDraw : Plan :=
  .seq (.one (.logic (fun _ => 0) (fun _ => 0) [] [] [] [] 3
    ⟨wire 0,some (constant 0)⟩)) (standard chooseSample 0 "pick")

#guard audit (standard chooseSample 0 "pick") == (some [#[3]],[2,2])
#guard audit rejectBeforeDraw == (none,[])
#guard rejectBeforeDraw.work == 8

-- A public repetition count need not fit in memory as a list of phases.
def many : Implementation := {chooseSample with
  algorithms := [⟨"many",["s"],["y"],.loop "i" .kappa
    (.select {buf := "y"} {buf := "s"} {buf := "a"} {buf := "b"})⟩]}

#guard (standard many 0 "many").work == 0
#guard (standard many (10^50) "many").work == 8*10^50

-- A missing unchosen port is harmless. A missing chosen port rejects.
def partialSelect : Implementation where
  name := "one missing address"
  buffers := [⟨"s",1,1⟩,⟨"x",1,2⟩,⟨"y",1,2⟩]
  algorithms := [⟨"pick",["s","x"],["y"],
    .select {buf := "y"} {buf := "s"} {buf := "x"} {buf := "x",idx := {base := 2}}⟩]

def partialRun (s : Nat) :=
  (standard partialSelect 1 "pick").run partialSelect 1 localOnly "pick" [#[s],#[2]] []

#guard partialRun 1 == some ([#[2]],[])
#guard (partialRun 0).isNone

example (k : Nat) :
    (standard advQ k "f").Implements (ops := 1) ⟨advQ,"f",k⟩ :=
  standard_correct _ (by simp [SupportedProgram,Subprograms,advQ,Supported]) (by decide) _ _
#guard (standard advQ 1 "f").work == 0

-- A loop whose block widths depend on its index must sum the individual
-- schedules. A loop using the index only for routing can keep one body.
def indexed : Implementation where
  name := "public loop"
  buffers := [⟨"x",1,"i"⟩]
  algorithms := [⟨"vary",[],[],.loop "i" 4
    (.select {buf := "x"} {buf := "x"} {buf := "x"} {buf := "x"})⟩]

#guard !(wiredProgram indexed)
#guard (standard indexed 0 "vary").work ==
  ((standard indexed 0 "vary").phases.map Phase.work).sum

def checkProduct (g : Implementation) (args : List (Array Nat))
    (expected : Option (List Nat)) : IO Unit := do
  let p := standard g 1 "Mul"
  let out := p.run g 1 localOnly "Mul" args []
  unless p.work > 0 && out == expected.map (fun xs => ([xs.toArray],[])) do
    throw (IO.userError s!"{g.name} returned an unexpected result")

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

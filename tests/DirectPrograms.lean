import SigabaNeoStd.Circuit.Direct.Codec
import SigabaNeoStd.Tests.Submission.FirstNonzero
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

theorem mixed_supported : SupportedProgram mixed := by
  simp [SupportedProgram,Subprograms,mixed,Supported,SupportedList,kernel_uniform]

example (k : Nat) :
    (standard mixed k "mix").Implements (ops := 0) ⟨mixed,"mix",k⟩ :=
  standard_correct _ mixed_supported (by decide) _ _

-- A nonzero high index bit must suffice. Invalid index 3 suppresses the validity flag.
#eval checkNet mixed 0 "mix" 14 4 (1+2*8+3*64+2*512+2048) 11 [.coins 11 3,.valid 3]
#eval checkNet mixed 0 "mix" 14 4 (1+2*8+3*64+2048) 12 [.coins 11 3,.valid 3]
#eval checkNet mixed 0 "mix" 14 4 (1+2*8+3*64+3*512+2048) 0 [.coins 11 3,.valid 3]
#eval compareProgram mixed 0 "mix" [#[1,2,3],#[2]] [true,false,false,true] false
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

-- Only unexpanded subcircuit invocations are rejected by the translation.
#guard !wired adv (.invoke "unknown" [] [])
#guard wiredProgram mixed
#guard (standard mixed 0 "mix").work == 99 + 6 + 12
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

-- Handwritten plans must return with balanced enable scopes.
#guard audit (.one .enter) == (none,[])
#guard audit (.one .leave) == (none,[])
#guard !balancedScopes 0 [.enter]
#guard !balancedScopes 0 [.leave,.enter]
#guard !balancedScopes 0 [.advance none (nextEnable 1) []]
#guard balancedScopes 0 [.enter,.enter,.leave,.leave]

-- The declared family itself is used for execution, assembly and scoring.
open SigabaNeo.Tests.Submission

example : FirstNonzero.data.Realized := FirstNonzero.1.1.2.2

def submittedScan (k : Nat) := standard firstNonzero k "Echo"

example (k : Nat) : FirstNonzero.data.network k "Echo" = submittedScan k := rfl

-- The closed submission has the claimed count for every public bound.
example (k : Nat) : (FirstNonzero.data.network k "Echo").work = 104 * k := by
  let idx : Ref := {buf := "indices",idx := {terms := [("j",1)]}}
  let read := Node.gather {buf := "y"} "a" idx
  change ((emit firstNonzero k library (.until "j" .kappa {buf := "y"} read)).make
    (firstNonzero.sizeEnv k)).work = _
  rw [until_work]
  have cost (e : WiringEnv) : ((emit firstNonzero k library read).make e).work = 87 := by
    change (Template.lookup e {buf := "y"} "a" idx 3 2 2 2).work = _
    rfl
  have stop (e : WiringEnv) : (advance firstNonzero k {buf := "y"} (writes read) e).work = 17 := by rfl
  simp [cost,stop,Size.eval,Nat.mul_comm]

def scanRows (index : Array Nat) : Option (List (Array Nat)) × List Nat :=
  let n := index.size
  ((submittedScan n).run firstNonzero n recordDraws "Echo"
    [#[0,2,1],index]).run []

#guard scanRows #[] == (some [#[0]],[])
#guard scanRows #[0,0,0] == (some [#[0]],[])
#guard scanRows #[0,1,3] == (some [#[2]],[])
#guard scanRows #[2,1,3] == (some [#[1]],[])
#guard scanRows #[0,0,3] == (none,[])
#guard scanRows #[3,1,2] == (none,[])
#guard (submittedScan 0).work == 0
#guard (submittedScan (10^50)).work == 104 * 10^50

-- Address 1 stops on the high bit. The bad second index has a low
-- validity wire but its enable wire is false, so the result is still 2.
#eval checkNet firstNonzero 2 "Echo" 10 6 (24+64+3*256) 14
  [.gated 2 (.valid 3),.gated 4 (.valid 5)]
#eval checkNet firstNonzero 2 "Echo" 10 6 (24+2*256) 61
  [.gated 2 (.valid 3),.gated 4 (.valid 5)]

-- Include an empty table, zero-bit buses, unreachable rows, widening,
-- overflow, and partial final address ranges.
def lookupExample (n w d out : Nat) : Implementation where
  name := "table"
  buffers := [⟨"a",.const n,.const w⟩,⟨"i",1,.const d⟩,⟨"y",1,.const out⟩]
  algorithms := [⟨"read",["a","i"],["y"],.gather {buf := "y"} "a" {buf := "i"}⟩]

example (n w d out κ ops : Nat) :
    (standard (lookupExample n w d out) κ "read").Implements (ops := ops)
      ⟨lookupExample n w d out,"read",κ⟩ := by
  apply standard_correct
  · simp [SupportedProgram,Subprograms,lookupExample,Supported]
  · rfl

def checkTables : IO Unit := do
  for n in [:7] do
    for w in [:4] do
      for d in [:4] do
        for v in [:4] do
          let g := lookupExample n w d v
          let a := ((List.range n).map (fun j => (j+3)%2^w)).toArray
          let p := standard g 0 "read"
          for k in [:2^d] do
            let actual := p.run g 0 localOnly "read" [a,#[k]] []
            let expected := (a[k]?.filter (· < 2^v)).map (fun t => ([#[t]],[]))
            unless actual == expected do
              throw (IO.userError s!"gather failed for {(n,w,d,v,k)}")

#eval checkTables
#eval checkNet (lookupExample 2 3 1 2) 0 "read" 7 3 (2+4*8) 6 [.valid 2]
#eval checkNet (lookupExample 2 3 1 2) 0 "read" 7 3 (2+4*8+64) 0 [.valid 2]
#eval checkNet (lookupExample 2 2 1 4) 0 "read" 5 4 (1+3*4+16) 3 []
#guard (Direct.gather 100 3 2).work == 4*(14+12)
#guard (Direct.gather 3 3 (10^50)).work == 3*(7*10^50+12)+10*10^50+1

-- Two writes to one cell, including a gather that aliases its table.
-- The whole three-word buffer is retained once. The two read-only inputs
-- are routed unchanged. The second round is disabled by the first.
def aliasing : Implementation where
  name := "in-place read"
  buffers := [⟨"a",3,2⟩,⟨"i",1,2⟩,⟨"stop",1,1⟩]
  algorithms := [⟨"update",["a","i","stop"],["a"],.until "j" 2 {buf := "stop"} (.seq [
    .copy {buf := "a",idx := {base := 1}} {buf := "i"} 1,
    .gather {buf := "a",idx := {base := 1}} "a" {buf := "i"}])⟩]

example (n : Nat) :
    (standard aliasing n "update").Implements (ops := 0) ⟨aliasing,"update",n⟩ := by
  apply standard_correct
  · simp [SupportedProgram,Subprograms,aliasing,Supported,SupportedList]
  · decide

#guard (standard aliasing 0 "update").work == 2*(87+3+4*6)
#guard (standard aliasing 0 "update").run aliasing 0 localOnly "update" [#[1,0,3],#[2],#[1]] [] ==
  some ([#[1,3,3]],[])
#eval compareProgram aliasing 0 "update" [#[1,0,3],#[1],#[1]] []
#eval compareProgram aliasing 0 "update" [#[1,0,3],#[3],#[1]] [] true

-- The oracle replies control subsequent draws, queries, and the state
-- retained on exit. The final two-bit draw is outside the loop.
def requests : Implementation where
  name := "bounded interaction"
  buffers := [⟨"bit",1,1⟩,⟨"stop",1,1⟩,⟨"rest",1,2⟩]
  algorithms := [⟨"ask",[],["bit","stop","rest"],.seq [
    .until "j" .kappa {buf := "stop"} (.seq [
      .call ⟨Ops.Uniform,Ops.Uniform.tm⟩ [1,1] [] [{buf := "bit"}],
      .oracle "0" [({buf := "bit"},1)] [({buf := "stop"},1)]]),
    .call ⟨Ops.Uniform,Ops.Uniform.tm⟩ [1,2] [] [{buf := "rest"}]]⟩]

example (n : Nat) :
    (standard requests n "ask").Implements (ops := 1) ⟨requests,"ask",n⟩ := by
  apply standard_correct
  · simp [SupportedProgram,Subprograms,requests,Supported,SupportedList,kernel_uniform]
  · decide

def auditRequests (m stopAt : Nat) : Option (List (Array Nat)) × List Nat :=
  let handler : Handler Audit := {recordDraws with
    oracle := fun name ins outs => do
      guardM (name == "0" && ins == [([1],1)] && outs == [(1,1)])
      modify (· ++ [7])
      let trace ← get
      return [[if trace.length = 2*stopAt then 1 else 0]]}
  ((standard requests m "ask").run requests m handler "ask" []).run []

#guard auditRequests 0 1 == (some [#[0],#[0],#[3]],[2])
#guard auditRequests 100 3 == (some [#[1],#[1],#[3]],[1,7,1,7,1,7,2])
#guard auditRequests 2 3 == (some [#[1],#[0],#[3]],[1,7,1,7,2])
#guard (standard requests 100 "ask").work == 1100

def requestPorts : List PortMap :=
  [.gated 4 (.coins 0 1),.gated 5 (.oracle "0" 6 1 1 1),
   .gated 7 (.coins 2 1),.gated 8 (.oracle "0" 9 1 3 1),.coins 4 2]

-- Change the dummy inputs of round two after round one has stopped.
-- The disabled payload pin may change. The three result words must not.
#eval checkNet requests 2 "ask" 6 10 19 123 requestPorts
#eval checkNet requests 2 "ask" 6 10 23 635 requestPorts
#eval checkNet requests 2 "ask" 6 10 25 506 requestPorts

-- The inner loop starts enabled on each live outer iteration. Its exit
-- restores the outer enable for the following draw. An invalid outer
-- stop address on the third iteration matters only if it is reached.
def nested : Implementation where
  name := "nested loops"
  buffers := [⟨"flags",2,1⟩,⟨"v",1,1⟩,⟨"last",1,1⟩]
  algorithms := [⟨"run",["flags"],["v","last"],
    .until "i" 3 {buf := "flags",idx := {terms := [("i",1)]}} (.seq [
      .until "j" 2 {buf := "v"} (.call ⟨Ops.Uniform,Ops.Uniform.tm⟩ [1,1] [] [{buf := "v"}]),
      .call ⟨Ops.Uniform,Ops.Uniform.tm⟩ [1,1] [] [{buf := "last"}]])⟩]

example (n : Nat) :
    (standard nested n "run").Implements (ops := 0) ⟨nested,"run",n⟩ := by
  apply standard_correct
  · simp [SupportedProgram,Subprograms,nested,Supported,SupportedList,kernel_uniform]
  · decide

def runNested (flags : Array Nat) (cs : List Bool) :=
  (standard nested 0 "run").run nested 0 localOnly "run" [flags] cs

#guard runNested #[0,1] [true,false,false,true,true,false] == some ([#[1],#[1]],[false])
#guard runNested #[1,0] [true,false] == some ([#[1],#[0]],[])
#guard (runNested #[0,0] (List.replicate 12 true)).isNone
#guard (standard nested 0 "run").work == 3*(2*7+11)

-- All three outer rounds have physical slots. Skip both inner slots and
-- the bad stop address of a disabled outer round.
#eval checkNet nested 0 "run" 11 13 5 21
  [.gated 2 (.coins 2 1),.gated 3 (.coins 3 1),.gated 4 (.coins 4 1),
   .gated 5 (.coins 5 1),.gated 6 (.coins 6 1),.gated 7 (.coins 7 1),
   .gated 8 (.coins 8 1),.gated 9 (.coins 9 1),.gated 10 (.coins 10 1),
   .gated 11 (.valid 12)]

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

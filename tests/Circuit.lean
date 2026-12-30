import SigabaNeoStd.Circuit.Examples.PolyMul
import SigabaNeoStd.Circuit.ExactReport
import SigabaNeoStd.Machines.ComponentMachine.Prog
import SigabaNeoDSL.Tests.Toy

/-! Regressions for implementation circuits (docs/CIRCUIT.md). -/

namespace SigabaNeo.Tests.Direct

open SigabaNeo.ComponentMachines SigabaNeo.Tape SigabaNeo.Tape.Prog

private def pass : Circuit.Component where
  name := "Pass"
  params := ["w"]
  inputs := [{name := "x", width := .var "w"}]
  outputs := [{name := "y", width := .var "w"}]
  meaning := fun _ xs _ => xs

private def clearSize : Prog 2 := .prim (.clear 0)

-- For every width the input already occupies the output tape. Only the size tape is cleared.
example : (toComponent (progM clearSize)).Implements pass fun ps => exactTime clearSize (canon pass 2 ps) := by
  refine implements_prog_direct pass clearSize trivial rfl (P := ∅) (by simp)
    (ObP.of_obl (.prim _) rfl (by simp)) (fun _ => rfl) ?_
  intro ps xs hx
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp (show ps.length = 1 from hx.1)
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.2.1.1)
  funext i
  fin_cases i <;> simp [clearSize, Circuit.Component.inputStore, Circuit.Component.outputStore, Circuit.Component.words, pass]

-- The same machine that proves the word law must have room for every port.
private def twoPorts : Circuit.Component where
  name := "TwoPorts"
  params := []
  inputs := []
  outputs := [{ name := "a", count := 0, width := 1 }, { name := "b", width := 1 }]
  meaning _ _ _ := [[], [1]]

example (m : Circuit.Impl twoPorts) : ∃ A : Circuit.ComponentMachine,
    A.Implements twoPorts m.steps ∧ 2 ≤ A.tapes ∧ A.descLen ≤ m.size := m.machine

-- Neither the high bits nor surplus elements may disappear in the tape encoding.
private def oneBit (out : List ℕ) : Circuit.Component where
  name := "OneBit"
  params := []
  inputs := []
  outputs := [{ name := "a", width := 1 }]
  meaning _ _ _ := [out]

example : IsEmpty (Circuit.Impl (oneBit [2])) := by
  refine ⟨fun m => ?_⟩
  have h := m.shaped [] [] ⟨rfl, ⟨rfl, by simp [oneBit]⟩, rfl⟩ [] rfl
  simp [Circuit.Component.Shaped, oneBit, Size.eval] at h

example : IsEmpty (Circuit.Impl (oneBit [0, 1])) := by
  refine ⟨fun m => ?_⟩
  have h := m.shaped [] [] ⟨rfl, ⟨rfl, by simp [oneBit]⟩, rfl⟩ [] rfl
  simp [Circuit.Component.Shaped, oneBit, Size.eval] at h

end SigabaNeo.Tests.Direct

open SigabaNeo SigabaNeo.DSL SigabaNeo.Circuit SigabaNeo.Circuit.Examples.PolyMul

-- Even an empty body pays for every padded input bit and the length word.
private def inputOnly : Implementation where
  name := "input"
  buffers := [⟨"data", .kappa, 8⟩, ⟨"len", 1, 4⟩]
  algorithms := [⟨"load", ["data", "len"], [], .seq []⟩]

#guard (⟨inputOnly, "load", 5⟩ : Program 0).cost == 1 + Program.descLen inputOnly + 44

/-! ### Exact work functions -/

namespace ExactExamples

-- An ordinary one-byte copy pays eight bits of glue and one step. A loop adds a counter.
def echo : Implementation where
  name := "copy"
  buffers := [⟨"x", 1, 8⟩, ⟨"y", 1, 8⟩]
  algorithms := [⟨"Echo", ["x"], ["y"],
    .loop "i" (.add .kappa 1) (.copy {buf := "y"} {buf := "x"} 1)⟩]

#guard ExactWork.work echo echo.algorithms.head! 128 == 1290
#guard ExactWork.work echo echo.algorithms.head! (2^100) == 10 * (2^100 + 1)
#guard (⟨echo, "Echo", 128⟩ : Program 0).cost == 1341

-- The loop variable shadows a named size. The body needs the actual index, including zero.
def varying : Implementation where
  name := "varying"
  sizes := [("i", 100)]
  buffers := [⟨"x", .kappa, 8⟩, ⟨"y", .kappa, 8⟩]
  algorithms := [⟨"F", ["x"], ["y"], .loop "i" .kappa (.copy {buf := "y"} {buf := "x"} "i")⟩]

#guard ExactWork.work varying varying.algorithms.head! 0 == 0
#guard ExactWork.work varying varying.algorithms.head! 4 == 56
#guard (ExactWork.deferSteps varying varying.algorithms.head! 4).glue == 56

def nested : Implementation where
  name := "nested"
  buffers := ["x", "q", "y"].map (fun b => ⟨b, 1, 8⟩)
  subcircuits := [{
    name := "Add"
    body := .call ⟨Word.AddMod, Word.AddMod.columns⟩ [8]
      [{buf := "x"}, {buf := "x"}, {buf := "q"}] [{buf := "y"}] }]
  algorithms := [⟨"Use", ["x", "q"], ["y"], .loop "j" .kappa (.invoke "Add" [] [])⟩]

#guard nested.errors == []
#guard (ExactWork.deferSteps nested nested.algorithms.head! (2^100)).terms.map (·.count) == [2^100]
#guard (ExactWork.deferSteps nested nested.algorithms.head! 0).terms.isEmpty
#guard ExactWork.work nested nested.algorithms.head! 4 ==
  4 * (Word.AddMod.columns.steps [8] + 34)

-- Compare the expanded node with the reference model on a parallel loop and a full-bound
-- stop test, including the stop head movement and a shadowed index in the inner body.
def bounded : Node :=
  .parallel "i" 2 (.until "i" 3 {buf := "x", idx := {terms := [("i", 1)]}}
    (.copy {buf := "y"} {buf := "x"} "i"))

#guard (ExactWork.ofNode varying bounded).eval 4 (varying.sizeEnv 4) ==
    Program.exactWork varying 4 bounded (varying.sizeEnv 4)

#guard (ExactWork.deferSteps schoolbook schoolbook.algorithms.head! 4).value ==
    Program.exactWork schoolbook 4 (schoolbook.body schoolbook.algorithms.head!) (schoolbook.sizeEnv 4)

end ExactExamples

/-! ### Orders of size expressions -/

private def roots : Implementation := circuit "integer roots"
  sizes
    r := nthRoot(3, κ * κ)
    n := 2 ^ nthRoot(2, κ)

#guard roots.sizeEnv 27 "r" == 9
#guard roots.sizeEnv 15 "n" == 8
#guard roots.sizeEnv 16 "n" == 16
#guard Size.order (.nthRoot 2 .kappa) == none
#guard Size.order (.nthRoot 3 8) == some 0
#guard (Size.nthRoot 2 (.var "x")).mentions "x"
#guard (Size.nthRoot 2 (.var "x") |>.subst1 "x" .kappa).evalK 15 == 3
#guard (Size.nthRoot 0 .kappa).evalK 0 == 1

#guard Size.order (.mul .kappa (.clog2 .kappa)) == some ⟨1, 1⟩
#guard Size.order (.pow2 (.add (.clog2 .kappa) 1)) == some ⟨1, 0⟩
#guard Size.order (.pow2 (.mul 3 (.clog2 .kappa))) == some ⟨3, 0⟩
#guard Size.order (.add (.mul .kappa .kappa) (.mul .kappa (.clog2 .kappa))) == some ⟨2, 0⟩
-- `log log κ`, `2^κ`, a variable and the constant `0` have no certified order.
#guard Size.order (.clog2 (.clog2 .kappa)) == none
#guard Size.order (.pow2 .kappa) == none
#guard Size.order (.var "n") == none
#guard Size.order 0 == none

-- Zeros and smaller nested logarithms can be discarded only with matching bounds.
#guard Size.order (.add (.clog2 (.clog2 .kappa)) (.clog2 .kappa)) == some ⟨0, 1⟩
#guard Size.order (.add (.clog2 (.clog2 .kappa)) 1) == none
#guard Size.order (.add (.clog2 1) .kappa) == some ⟨1, 0⟩
#guard Size.order (.add (.mul (.clog2 1) (.pow2 .kappa)) .kappa) == some ⟨1, 0⟩
#guard Size.order (.add (.clog2 (.clog2 .kappa)) (.pow2 .kappa)) == none
#guard Size.order (.mul .kappa (.clog2 (.clog2 .kappa))) == none
#guard Size.order (.add (.var "n") .kappa) == none

example {e : Size} {r : Rate} (h : e.order = some r) : IsTheta e.evalK r := Size.order_sound h

/-! ### Metrics separate the schoolbook and NTT products -/

#guard orders schoolbook == [some ⟨2, 2⟩, some ⟨1, 2⟩, some ⟨0, 2⟩]
#guard orders ntt == [some ⟨1, 3⟩, some ⟨0, 3⟩, some ⟨0, 2⟩]
/-! ### Both circuits compute the negacyclic product -/

/-- Deterministic pseudo-random coefficients. -/
def coeffs (seed n q : ℕ) : List ℕ := (List.range n).map fun i => (seed * 7919 + i * 104729 + i * i * 31) % q

/-- Both implementations agree with the definition at `κ` (`N = 2^{⌈log₂ κ⌉ + 1}`). -/
def agrees (κ q psi seed : ℕ) : Bool :=
  let N := 2 ^ (Nat.clog 2 κ + 1)
  let a := coeffs seed N q
  let b := coeffs (seed + 1) N q
  let ref := reference q a b
  runSchoolbook κ q a b == some [ref.toArray] && runNtt κ q psi a b == some [ref.toArray]

-- `N = 8, q = 17, ψ = 3`; `N = 16, q = 97, ψ = 28`; `N = 32, q = 193, ψ = 125`.
#guard agrees 4 17 3 0 && agrees 4 17 3 5
#guard (powMod 28 16 97, powMod 125 32 193) == (96, 192)
#guard agrees 8 97 28 1 && agrees 16 193 125 2

/-! ### Static checks -/

example : schoolbook.Valid := by decide
example : ntt.Valid := by decide

def racy : Implementation := circuit "racy"
  sizes
    N := 2 ^ ⌈log₂ κ⌉
    w := 8
  buffers
    a b acc : N × w
    q : w
  -- Writing `acc_0` from every iteration of `parallel j` is a race.
  algorithm Mul (a b q) → (acc)
    parallel j < N
      acc ← Word.MulAddMod.columns⟨w⟩(acc, a[j], b, q)

#guard racy.errors == ["algorithm Mul: parallel j: the writes to acc overlap across iterations"]

def overlapping : Implementation := circuit "overlapping"
  sizes
    H := 2 ^ ⌈log₂ κ⌉
    w := 8
  buffers
    X T : 4 * H × w
    q tw : w
  -- `T_{2p}` and `T_{2p+2}` overlap across iterations.
  algorithm F (X q tw) → (T)
    parallel p < H
      T[2 * p], T[2 * p + 2] ← Word.ButterflyGS.columns⟨w⟩(X[p], X[H + p], tw, q)

#guard overlapping.errors == ["algorithm F: parallel p: two writes to T may overlap"]

def dependsOnPrevious : Implementation := circuit "copy previous"
  buffers
    X : 4 × 8
  algorithm F (X) → (X)
    parallel i < 3
      X[i + 1] ← X[i]

#guard dependsOnPrevious.errors ==
  ["algorithm F: parallel i: the read from X may race with a write"]

def aliasedOutputs : Implementation := circuit "subcircuit aliases"
  buffers
    X T : 4 × 8
  subcircuit Step (Y Z)
    parallel i < 3
      Y[i] ← X[i]
      Z[i + 1] ← X[i]
  algorithm F (X) → (T)
    Step(T, T)

#guard aliasedOutputs.errors == ["algorithm F: parallel i: two writes to T may overlap"]

def unknown : Implementation := circuit "unknown"
  buffers
    a : 1
  algorithm Mul (a) → (z)
    a ← Word.SubMod.columns⟨1⟩(a)

#guard unknown.errors ==
  ["algorithm Mul: unknown buffer z", "algorithm Mul: call SubMod: wrong number of inputs"]

/-! ### Components are collected from the circuit -/

#guard schoolbook.ops.map (·.component.name) == ["MulAddMod", "SubMod"]
#guard ntt.ops.map (·.component.name) == ["MulMod", "ButterflyGS", "ButterflyCT"]

/-! ### Several implementations of one Component

An implementation is a value with its proofs; here a second one reuses the machine and proofs of
the first under another label. -/

namespace Alt

def MulMod.copy : Impl Word.MulMod := { Word.MulMod.columns with label := "copy" }

/-- Another Component under the name `MulMod`: the meaning of `AddMod`. -/
def FakeMul : Component := { Word.AddMod with name := "MulMod" }

def FakeMul.columns : Impl FakeMul :=
  let m := Word.AddMod.columns
  ⟨"columns", m.cost, m.steps, m.size, m.machine.elim fun A h => ⟨A, ⟨h.1.halts, h.1.correct⟩, h.2⟩,
    m.shaped, m.tight⟩

/-- `AddMod` under another name. -/
def Plus : Component := { Word.AddMod with name := "Plus" }

def Plus.columns : Impl Plus :=
  let m := Word.AddMod.columns
  ⟨"columns", m.cost, m.steps, m.size, m.machine.elim fun A h => ⟨A, ⟨h.1.halts, h.1.correct⟩, h.2⟩,
    m.shaped, m.tight⟩

end Alt

-- Count every call at its actual arguments, including repeated uses of an alias.
-- The zero-multiplicity term contributes no work.
private def extraCalls : ExactWork.Formula :=
  .add (.sum "i" 3 (.steps ⟨Word.AddMod, Word.AddMod.columns⟩ [.add "i" 1]))
    (.add (.scale 17 (.steps ⟨Alt.Plus, Alt.Plus.columns⟩ [8]))
      (.scale 0 (.steps ⟨Word.MulMod, Word.MulMod.columns⟩ [64])))

#guard extraCalls.eval 4 (fun _ => 0) ==
  ([1,2,3].map fun w => Word.AddMod.columns.steps [w]).sum + 17 * Word.AddMod.columns.steps [8]

def twoMuls : Implementation := circuit "two multiplications"
  sizes
    w := 8
  buffers
    a b c d q : w
  algorithm Mul (a b q) → (c d)
    c ← Word.MulMod.columns⟨w⟩(a, b, q)
    d ← Alt.MulMod.copy⟨w⟩(a, b, q)

#guard twoMuls.errors == []
#guard twoMuls.ops.map (fun o => (o.component.name, o.impl.label)) == [("MulMod", "columns"), ("MulMod", "copy")]
#guard (Report.componentGroups twoMuls).map (fun (o, os) => (o.component.name, os.length)) == [("MulMod", 2)]
-- A call shows the label of the implementation when the Component has several.
#guard ((twoMuls.algorithms.head!.body.lines (Report.multi twoMuls) 0).map (·.math.latex)) ==
  ["{c}_{0} \\gets {{\\mathsf{MulMod}}^{\\text{columns}}}_{w}\\left({a}_{0},{b}_{0},{q}_{0}\\right)",
   "{d}_{0} \\gets {{\\mathsf{MulMod}}^{\\text{copy}}}_{w}\\left({a}_{0},{b}_{0},{q}_{0}\\right)"]

/-- Two Components named `MulMod`, and two implementations labelled `columns` with different costs. -/
def clash : Implementation := circuit "clash"
  sizes
    w := 8
  buffers
    a b c d e q : w
  algorithm Mul (a b q) → (c d e)
    c ← Word.MulMod.columns⟨w⟩(a, b, q)
    d ← Alt.FakeMul.columns⟨w⟩(a, b, q)
    e ← Alt.Plus.columns⟨w⟩(a, b, q)

#guard clash.errors == ["Component MulMod: two different implementations labelled 'columns'"]

/-! ### Hashes ignore names and implementations, and see meanings -/

/-- A circuit using `AddMod` itself, to compare with `Plus`. -/
def agreesAdd : Implementation := circuit "add"
  sizes
    w := 8
  buffers
    a b c q : w
  algorithm Add (a b q) → (c)
    c ← Word.AddMod.columns⟨w⟩(a, b, q)

open Lean Meta in
/-- The hashes the report gives to the Components of an implementation, by name. -/
unsafe def hashesOf (c : Name) : MetaM (List (String × String)) := do
  return (← Report.envInfo c).components.map fun i => (i.name, i.hash)

open Lean Meta in
unsafe def checkHashes : MetaM Unit := do
  let h ← hashesOf ``clash
  let mulHashes := (h.filter (·.1 == "MulMod")).map (·.2)
  unless mulHashes.length == 2 && mulHashes[0]! != mulHashes[1]! do
    throwError "the two MulMod Components should have different hashes: {h}"
  let some plus := h.lookup "Plus" | throwError "no Plus"
  let some add := (← hashesOf ``agreesAdd).lookup "AddMod" | throwError "no AddMod"
  unless plus == add do throwError "renaming changed the hash: {plus} {add}"
  let t ← hashesOf ``twoMuls
  unless t.length == 1 do throwError "two implementations of one Component are one Component: {t}"

#eval checkHashes

-- The evaluated call survives even though the syntax walk cannot see its constructor.
opaque cachedOperation : Op := ⟨Word.AddMod, Word.AddMod.columns⟩

def hiddenCircuit : Implementation where
  name := "hidden"
  buffers := ["a", "b", "q", "c"].map fun b => ⟨b, 1, 8⟩
  algorithms := [⟨"Add", ["a", "b", "q"], ["c"], .call cachedOperation [8]
    [{buf := "a"}, {buf := "b"}, {buf := "q"}] [{buf := "c"}]⟩]

/-- error: missing hash or definition for Component AddMod -/
#guard_msgs in
#circuit_report hiddenCircuit

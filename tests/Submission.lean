import SigabaNeoDSL.Tests.Submission.SizedProblem
import SigabaNeoDSL.Tests.Submission.Immediate
import SigabaNeoStd.Tests.Submission.Schoolbook
import SigabaNeoStd.Tests.Submission.Transform
import SigabaNeo.Standings

/-! Regression checks for the complete DSL target with circuit submissions. -/

namespace SigabaNeo.Tests.Submission
open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

example : SizedProblem.oracles.length = 3 := rfl
example : (SizedProblem.assumptions 1).H () = growth(2 ^ κ) := rfl

example : Submission.Goal Fast Fast.assumptions Immediate.data := Immediate
example : Immediate.data.Valid (Registry.initial Fast.assumptions) := Immediate.2
example : Immediate.data.circuit = idleCircuit := rfl
-- Algorithm `Echo` runs the algorithm of the same name in the circuit.
example (κ : ℕ) : Immediate.data.program κ .Echo = ⟨idleCircuit, "Echo", κ⟩ := rfl

-- A missing algorithm used to run as an empty word, even though the circuit was valid.
noncomputable def withCircuit (g : Circuit.Implementation) : Submission Fast Fast.registry :=
  { Immediate.data with «circuit» := g, paper := .trace }

example : ¬ SigabaNeo.Spec Fast Fast.registry (withCircuit {idleCircuit with algorithms := []}) :=
  fun h => (by decide : ¬ (withCircuit {idleCircuit with algorithms := []}).Matches) h.1.2.1

example : ¬ (withCircuit {idleCircuit with vocabulary := 2}).Matches := by decide

-- Order contains only declared algorithms, even on a wiring-only submission.
#guard Circuit.scoreVector [("Echo",3),("Sim",1)] ["Sim","Echo"] == some [1,3]
#guard Circuit.scoreVector [("Sim",1),("Echo",3)] ["Sim","Echo"] == some [1,3]
#guard Circuit.scoreVector [("Echo",0),("Sim",1)] ["Echo"] == some [0]
#guard (Circuit.scoreVector [("Echo",0)] ["Echo","gateKinds"]).isNone
#guard (Circuit.scoreVector [("Echo",0)] ["Echo","uniqueComponent"]).isNone
#guard (Circuit.scoreVector [("Echo",0)] ["Sim"]).isNone
#guard (Circuit.scoreVector [("Echo",0)] ["Echo","Echo"]).isNone
#guard (Circuit.scoreVector [("Echo",0),("Echo",1)] ["Echo"]).isNone
#guard (Circuit.scoreVector [("Echo",0)] []).isNone
#guard (Circuit.scoreVector [("",0)] [""]).isNone
#guard Circuit.scoreVector [("gateKinds",37)] ["gateKinds"] == some [37]

-- At this index the schoolbook circuit uses fewer NANDs, even though
-- Transform has a better asymptotic source bound.
set_option maxHeartbeats 4000000 in
example : Schoolbook.data.score 4 ["Mul"] = some [525112] := by decide +kernel
set_option maxHeartbeats 4000000 in
example : Transform.data.score 4 ["Mul"] = some [549600] := by decide +kernel

-- The deterministic algorithm `Mul` calls no randomized Component.
example : Transform.data.Deterministic := Transform.1.2.choose

end SigabaNeo.Tests.Submission

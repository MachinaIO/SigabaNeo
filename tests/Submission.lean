import SigabaNeoDSL.Tests.Submission.SizedProblem
import SigabaNeoDSL.Tests.Submission.Immediate
import SigabaNeoStd.Tests.Submission.Schoolbook
import SigabaNeoStd.Tests.Submission.Transform
import SigabaNeoStd.Circuit.Asymptotic

/-! Regression checks for the complete DSL target with circuit submissions. -/

namespace SigabaNeo.Tests.Submission
open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

example : SizedProblem.oracles.length = 3 := rfl
example : (SizedProblem.assumptions 1).H () = growth(2 ^ κ) := rfl

example : Submission.Goal Fast Fast.assumptions Immediate.data := Immediate
example : Immediate.data.Valid (Registry.initial Fast.assumptions) := Immediate.2
example : Immediate.data.circuit = idleCircuit := rfl
example : Immediate.data.HasNandCosts [("Echo", 0)] := Immediate.nandCosts
example : ¬ Immediate.data.HasNandCosts [] := by
  intro h
  have := h.1.length_eq
  exact Nat.zero_ne_one this
example : ¬ Immediate.data.HasNandCosts [("Echo", 1)] := by
  intro h
  obtain ⟨k, _, he⟩ := (h.2 ("Echo", 1) (by simp)).exists
  exact Nat.zero_ne_one he
-- Algorithm `Echo` runs the algorithm of the same name in the circuit.
example (κ : ℕ) : Immediate.data.program κ .Echo = ⟨idleCircuit, "Echo", κ⟩ := rfl

-- A missing algorithm used to run as an empty word, even though the circuit was valid.
noncomputable def withCircuit (g : Circuit.Implementation) : Submission Fast Fast.registry :=
  { Immediate.data with «circuit» := g, paper := .trace }

example : ¬ SigabaNeo.Spec Fast Fast.registry (withCircuit {idleCircuit with algorithms := []}) :=
  fun h => (by decide : ¬ (withCircuit {idleCircuit with algorithms := []}).Matches) h.1.2.1

example : ¬ (withCircuit {idleCircuit with vocabulary := 2}).Matches := by decide

-- The scoring objective selects only unique certified rows, including zero cost.
open Circuit in
#guard (asymptoticCosts [("Echo", 3), ("Sim", 1)] (some ["Sim", "Echo"])).map
  (List.map Prod.fst) == some ["Sim", "Echo"]
open Circuit in
#guard (asymptoticCosts [("Echo", 0), ("Sim", 1)] (some ["Echo"])).isSome
open Circuit in
#guard [["Echo", "gateKinds"], ["Echo", "uniqueComponent"], ["Sim"], ["Echo", "Echo"], []].all
  fun order => (asymptoticCosts [("Echo", 0)] (some order)).isNone
#guard (Circuit.asymptoticCosts [("Echo", 0), ("Echo", 1)] (some ["Echo"])).isNone
#guard (Circuit.asymptoticCosts [("", 0)] (some [""])).isNone
#guard (Circuit.asymptoticCosts [("gateKinds", 37)] (some ["gateKinds"])).isSome

-- Check the actual schedules independently of the ranking API.
set_option maxHeartbeats 4000000 in
example : Schoolbook.data.nandWork "Mul" 4 = 525112 := by decide +kernel
set_option maxHeartbeats 4000000 in
example : Transform.data.nandWork "Mul" 4 = 549600 := by decide +kernel

-- The deterministic algorithm `Mul` calls no randomized Component.
example : Transform.data.Deterministic := Transform.1.2.choose

end SigabaNeo.Tests.Submission

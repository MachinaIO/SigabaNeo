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

-- The score must depend on algorithm names and costs, independent of the order in the file.
private def rounds (name : String) (n : Circuit.Size) : Circuit.Algorithm :=
  ⟨name, [], [], .loop "i" n (.seq [])⟩

private def workScore (algs : List Circuit.Algorithm) : ℕ :=
  ({idleCircuit with algorithms := algs} : Circuit.Implementation).score fun o => [o.work]

#guard workScore [rounds "Echo" .kappa, rounds "Sim" 1] ==
  workScore [rounds "Sim" 1, rounds "Echo" .kappa]
#guard workScore [rounds "Echo" .kappa, rounds "Sim" 1] !=
  workScore [rounds "Echo" 1, rounds "Sim" .kappa]

/-! ### Circuit scores order submissions -/

-- The DSL checks the full dependency closure of word implementations in both circuits.
-- The test problem has a trivial requirement and exercises only admission and ranking.
example : Transform.data.score < Schoolbook.data.score := by decide +kernel

-- The deterministic algorithm `Mul` calls no randomized Component.
example : Transform.data.Deterministic := Transform.1.2.choose

end SigabaNeo.Tests.Submission

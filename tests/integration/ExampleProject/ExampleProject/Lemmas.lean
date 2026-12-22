import SigabaNeoDSL.Tests.Examples

namespace ExampleProject
open SigabaNeo SigabaNeo.DSL.Tests

theorem simple : True := trivial

theorem boundedCost (c : ℕ → Fin 0 × List Bool → ℕ) :
    CostRate.Matches (fun κ ↦ ((idleImpl 0 κ).machine .Echo).executionCost (c κ)) ⊥ :=
  idle_cost c

end ExampleProject

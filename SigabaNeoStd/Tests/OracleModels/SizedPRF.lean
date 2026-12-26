import SigabaNeoStd.Foundations.StrongPRF
import SigabaNeoStd.Foundations.RandomOracle.Implementation

namespace SigabaNeo.Tests.OracleModels

open SigabaNeo.DSL SigabaNeo.Foundations Filter

-- A concrete problem fills a primitive's named settings in any order.
sigaba problem SizedPRF : StrongPRF where
  ℓ_out := fun κ ↦ κ + 1
  ℓ_in := fun κ ↦ 2 * κ
  implementation := ?
  Pseudorandom.t := growth(2 ^ κ)

example : SizedPRF = StrongPRFProblem (fun κ ↦ 2 * κ) (fun κ ↦ κ + 1) := rfl

end SigabaNeo.Tests.OracleModels

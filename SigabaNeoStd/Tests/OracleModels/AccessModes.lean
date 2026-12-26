import SigabaNeoStd.Primitives.StrongPRF
import SigabaNeoStd.Oracles.RandomOracle.Implementation

namespace SigabaNeo.Tests.OracleModels

open SigabaNeo.DSL SigabaNeo.Primitives SigabaNeo.Oracles Filter

-- A problem can allow the ordinary and mediated views of the same named model.
private theorem roExists : ∃ I, (RandomOracle id).Holds I :=
  ⟨RandomOracle.lazySampling id, RandomOracle.holds_lazySampling id⟩

sigaba problem AccessModes : StrongPRF where
  ℓ_in := id
  ℓ_out := id
  implementation := ?
  Pseudorandom.t := growth(2 ^ κ)
  oracles
    ViaGame := RandomOracle (mediated := roExists)
      ℓ := id
    Direct := RandomOracle
      ℓ := id

example : AccessModes.oracles = [mediated (RandomOracle id) roExists, RandomOracle id] := rfl

end SigabaNeo.Tests.OracleModels

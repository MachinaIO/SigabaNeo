import SigabaNeoDSL.Tests.Examples

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

sigaba problem Fixed : Example where
  Msg := Bool
  implementation := ?
  assumptions
    A := ToyLWE
      m := κ
      k := κ
      q := 0
      strength growth(2 ^ κ)
  oracles
    RO := RandomOracle
      ℓ := fun _ => 1

end SigabaNeo.DSL.Tests

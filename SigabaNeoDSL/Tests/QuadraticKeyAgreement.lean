import SigabaNeoDSL.Tests.KeyAgreement
import SigabaNeoDSL.Tests.RandomOracle

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-- Key agreement with a quadratic gap in the random-oracle model. -/
sigaba problem QuadraticKeyAgreement : KeyAgreement where
  M₁ M₂ St Key := ?
  implementation := ?
  Correct.δ := 1 / 2
  Secure.t  := growth(κ ^ 2)
  oracles
    RO := RandomOracle
      ℓ := fun κ => 4 * Nat.log2 (κ + 1) + 8
    Short := RandomOracle
      ℓ := fun κ => κ

#check QuadraticKeyAgreement

end SigabaNeo.DSL.Tests

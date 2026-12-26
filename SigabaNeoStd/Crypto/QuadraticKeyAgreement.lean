import SigabaNeoStd.Primitives.KeyAgreement
import SigabaNeoStd.Oracles.RandomOracle

namespace SigabaNeo.Crypto

open SigabaNeo.DSL SigabaNeo.Primitives SigabaNeo.Oracles

/-- The output length of the random oracle of `QuadraticKeyAgreement`: `4 log₂(κ + 1) + 8` bits,
enough for the tags of Merkle's puzzles. -/
def quadraticTagLen (κ : ℕ) : ℕ := 4 * Nat.log2 (κ + 1) + 8

/-- Key agreement with a quadratic gap in the random-oracle model. -/
sigaba problem QuadraticKeyAgreement : KeyAgreement where
  M₁ M₂ St Key := ?
  implementation := ?
  Correct.δ := 1 / 2
  Secure.t  := growth(κ ^ 2)
  oracles
    RO := RandomOracle
      ℓ := quadraticTagLen

end SigabaNeo.Crypto

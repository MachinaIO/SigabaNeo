import SigabaNeoDSL

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

/-- Two-message key agreement. -/
sigaba primitive KeyAgreement where
  types
    M₁ M₂ St Key
  given (unary κ)

  algorithms
    Alice₁ ()                 → (m₁ : M₁, st : St)  randomized
    Bob    (m₁ : M₁)          → (m₂ : M₂, k : Key)  randomized
    Alice₂ (st : St, m₂ : M₂) → (k : Key)

  game KeyMismatch :=
    (m₁, st) ← Alice₁
    (m₂, kB) ← Bob m₁
    kA ← Alice₂ st m₂
    return kA ≠ kB

  game KeyRecovery :=
    (m₁, st) ← Alice₁
    (m₂, k) ← Bob m₁
    send (m₁, m₂)
    k' ← receive
    return k' = k

  requirement Correct (δ : ℝ) := Pr[KeyMismatch] ≤ δ
  requirement Secure (t : Size .bound) := SearchHard KeyRecovery at t

end SigabaNeo.DSL.Tests

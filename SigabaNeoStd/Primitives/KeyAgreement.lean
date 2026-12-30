import SigabaNeoDSL

/-!
# Key agreement

`KeyAgreement` is two-message key agreement: Alice sends `m₁`, Bob answers `m₂` and outputs a key,
Alice outputs a key from her state and `m₂`. It is correct when the keys differ with probability at
most `δ`, and secure at `t` when an eavesdropper that sees the transcript recovers Bob's key only at
cost `≳ t · Pr`.
-/

namespace SigabaNeo.Primitives

open SigabaNeo.DSL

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

end SigabaNeo.Primitives

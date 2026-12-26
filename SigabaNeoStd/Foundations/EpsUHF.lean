import SigabaNeoStd.Foundations.UHF.Parameters

namespace SigabaNeo.Foundations

open SigabaNeo.DSL in
/-- An `ε`-bounded universal hash function (Definition 7.2, form (7.1)). -/
sigaba primitive EpsUHF where
  slots
    p : ℕ → UHF.BoundParams

  given UHF.boundParamsWord (p κ)

  algorithms
    H (k : Bits, m : Bits) → (t : Bits)

  game WellFormed :=
    (k, m) ← receive
    require UHF.IsKey (p κ).keyLen k ∧ UHF.IsMsg (p κ).msgLens m
    t ← H k m
    return t.length ≠ (p κ).digestLen

  game Collision :=
    (m₀, m₁) ← receive
    require UHF.IsMsg (p κ).msgLens m₀ ∧ UHF.IsMsg (p κ).msgLens m₁ ∧ m₀ ≠ m₁
    k ← uniformWord (p κ).keyLen
    t₀ ← H k m₀
    t₁ ← H k m₁
    return t₀ = t₁

  requirement DigestWellFormed := Pr[WellFormed] ≤ 0
  requirement Universal := Pr[Collision] ≤ ((p κ).eps : ℝ)

end SigabaNeo.Foundations

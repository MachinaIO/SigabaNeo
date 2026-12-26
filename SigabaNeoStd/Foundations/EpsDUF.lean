import SigabaNeoStd.Foundations.UHF.Parameters

namespace SigabaNeo.Foundations

open SigabaNeo.DSL in
/-- An `ε`-bounded difference unpredictable function over `Z_N` (Definition 7.5). -/
sigaba primitive EpsDUF where
  slots
    p : ℕ → UHF.DUFParams

  given UHF.dufParamsWord (p κ)

  algorithms
    H (k : Bits, m : Bits) → (t : Bits)

  game Canonical :=
    (k, m) ← receive
    require UHF.IsKey (p κ).keyLen k ∧ UHF.IsMsg (p κ).msgLens m
    t ← H k m
    return ¬ UHF.IsResidueWord (p κ).modulus t

  game Difference :=
    (m₀, m₁, δ) ← receive
    require UHF.IsMsg (p κ).msgLens m₀ ∧ UHF.IsMsg (p κ).msgLens m₁ ∧ m₀ ≠ m₁
    k ← uniformWord (p κ).keyLen
    t₀ ← H k m₀
    t₁ ← H k m₁
    return UHF.digest (p κ).modulus t₁ - UHF.digest (p κ).modulus t₀ = UHF.digest (p κ).modulus δ

  requirement DigestCanonical := Pr[Canonical] ≤ 0
  requirement DifferenceUnpredictable := Pr[Difference] ≤ ((p κ).eps : ℝ)

end SigabaNeo.Foundations

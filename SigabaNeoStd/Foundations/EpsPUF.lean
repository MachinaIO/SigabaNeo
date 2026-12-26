import SigabaNeoStd.Foundations.UHF.Parameters

namespace SigabaNeo.Foundations

open SigabaNeo.DSL in
/-- An `ε`-bounded pairwise unpredictable function (Definition 7.7, Attack Game 7.5). -/
sigaba primitive EpsPUF where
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

  game Pairwise :=
    m₀ ← receive
    require UHF.IsMsg (p κ).msgLens m₀
    k ← uniformWord (p κ).keyLen
    t₀ ← H k m₀
    send t₀
    (m₁, t₁) ← receive
    require UHF.IsMsg (p κ).msgLens m₁ ∧ m₁ ≠ m₀
    t ← H k m₁
    return t = t₁

  requirement DigestWellFormed := Pr[WellFormed] ≤ 0
  requirement PairwiseUnpredictable := Pr[Pairwise] ≤ ((p κ).eps : ℝ)

end SigabaNeo.Foundations

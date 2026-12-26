import SigabaNeoStd.Foundations.UHF.Parameters

namespace SigabaNeo.Foundations

open SigabaNeo.DSL in
/-- A multi-query UHF (Definition 7.3, Attack Game 7.2) at `2^κ`: the adversary outputs any number
of distinct messages and wins if two of them collide. -/
sigaba primitive MultiQueryUHF where
  slots
    p : ℕ → UHF.Params

  given UHF.paramsWord (p κ)

  algorithms
    H (k : Bits, m : Bits) → (t : Bits)

  game WellFormed :=
    (k, m) ← receive
    require UHF.IsKey (p κ).keyLen k ∧ UHF.IsMsg (p κ).msgLens m
    t ← H k m
    return t.length ≠ (p κ).digestLen

  game Collision :=
    (ms : List Bits) ← receive
    require (∀ m ∈ ms, UHF.IsMsg (p κ).msgLens m) ∧ ms.Nodup
    k ← uniformWord (p κ).keyLen
    ts ← Call.forEach (H k) ms
    return ¬ ts.Nodup

  requirement DigestWellFormed := Pr[WellFormed] ≤ 0
  requirement Secure := SearchHard Collision at Growth.linearExponent

end SigabaNeo.Foundations

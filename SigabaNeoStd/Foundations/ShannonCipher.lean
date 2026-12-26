import SigabaNeoStd.Foundations.Cipher.Parameters

namespace SigabaNeo.Foundations

open SigabaNeo.DSL in
/-- A Shannon cipher (Boneh–Shoup, Definition 2.1): correct and perfectly secure. -/
sigaba primitive ShannonCipher where
  slots
    p : ℕ → Cipher.Params

  given Cipher.paramsWord (p κ)

  algorithms
    E (k : Bits, m : Bits) → (c : Bits) randomized
    D (k : Bits, c : Bits) → (m : Bits)

  game Decryption :=
    (k, m) ← receive
    require Cipher.IsKey (p κ) k ∧ Cipher.IsMsg (p κ) m
    c ← E k m
    m' ← D k c
    return m' ≠ m

  game Hiding (real : Bool) :=
    (m₀, m₁) ← receive
    require Cipher.IsMsg (p κ) m₀ ∧ Cipher.IsMsg (p κ) m₁
    k ← uniformWord (p κ).keyLen
    c ← E k (if real then m₁ else m₀)
    send c

  requirement Correct := Pr[Decryption] ≤ 0
  requirement PerfectlySecure := Adv[Hiding] = 0

end SigabaNeo.Foundations

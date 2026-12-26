import SigabaNeoStd.Crypto.CipherParams

/-!
# Ciphers: perfect security and semantic security

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapter 2: a cipher
`E = (E, D)` defined over `(K, M, C)`, written in the definition language (docs/DSL.md). Two
primitives share its syntax:

* `ShannonCipher p`: correctness and **perfect security** (Definition 2.1, p. 8, in the form of
  a distinguishing game with advantage `0`: for a uniform key, no adversary, at any cost, tells
  `E(k, m₀)` from `E(k, m₁)` for messages of its choice);
* `Cipher p`: correctness and **semantic security** (Attack Game 2.1 and Definition 2.2, p. 16;
  computational ciphers, Definition 2.10, p. 30), with squared advantage measured against
  `2^n` (`Growth.linearExponent`).

**Spaces.** The key space is `K = {0,1}^ℓ` (`keyLen`), and the key is uniform, as in the book
(`k ←R K`). The message space `M` is the set of words whose length lies in `msgLens`. Every
algorithm receives first the parameters `(1^λ, 1^ℓ, msgLens)` (`Cipher.paramsWord`); the
index `κ` of a family of parameters `p` is the security parameter.

**Requirements.** `Correct`: for every key in `K` and message in `M` chosen by the adversary,
`D(k, E(k, m)) = m` with probability `1`. `PerfectlySecure`: the adversary chooses `m₀, m₁ ∈ M`
and gets `E(k, m_b)` for a uniform key; its advantage is `0` (`Adv[Hiding] = 0`).
`SemanticallySecure`: the same game with messages of the same length, at `2^κ`.
-/

namespace SigabaNeo.Primitives

open SigabaNeo.DSL in
/-- A semantically secure cipher (Boneh–Shoup, Definitions 2.2 and 2.10): correct, and no
adversary of cost `T` has squared advantage much above `T / 2^n` in Attack Game 2.1. -/
sigaba primitive Cipher where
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

  game Semantic (real : Bool) :=
    (m₀, m₁) ← receive
    require Cipher.IsMsg (p κ) m₀ ∧ Cipher.IsMsg (p κ) m₁ ∧ m₀.length = m₁.length
    k ← uniformWord (p κ).keyLen
    c ← E k (if real then m₁ else m₀)
    send c

  requirement Correct := Pr[Decryption] ≤ 0
  requirement SemanticallySecure := DecisionHard Semantic at Growth.linearExponent

end SigabaNeo.Primitives

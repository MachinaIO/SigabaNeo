import SigabaNeoStd.Crypto.UHFParams

/-!
# Universal, difference unpredictable and pairwise unpredictable hash functions

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapter 7: a keyed hash function
`H` defined over `(K, M, T)` (Definition 7.4, p. 255), written in the definition language
(docs/DSL.md). Five primitives share its syntax:

* `EpsUHF p`: an **`ε`-bounded universal hash function** (Attack Game 7.1, p. 253;
  Definition 7.2, p. 254), in the equivalent form (7.1), p. 254: for all distinct
  `m₀, m₁ ∈ M`, `Pr_k[H(k, m₀) = H(k, m₁)] ≤ ε`;
* `UHF p`: a **computational UHF** (Definition 7.2, third item): Attack Game 7.1 at `2^n`;
* `MultiQueryUHF p`: a **multi-query UHF** (Attack Game 7.2 and Definition 7.3, p. 254) at `2^n`;
* `EpsDUF p`: an **`ε`-bounded difference unpredictable function** (Attack Game 7.3, p. 268;
  Definition 7.5, pp. 268–269, in the equivalent form stated after Remark 7.3, p. 269), with
  digest space `T = Z_N`;
* `EpsPUF p`: an **`ε`-bounded pairwise unpredictable function** (Attack Game 7.5 and
  Definition 7.7, p. 275), a game of two rounds: the adversary chooses `m₀`, sees `H(k, m₀)`, then
  outputs `(m₁, t₁)`.

**Spaces.** Keys are uniform in `K = {0,1}^ℓ` (`keyLen`), as in the book (`k ←R K`). The message
space `M` is the set of words whose length lies in `msgLens`. The digest space is
`T = {0,1}^t` (`digestLen`) for the UHF and PUF notions, and `T = Z_N` (`modulus`) for an
`ε`-DUF, where an element `z ∈ Z_N` is the word of exactly `w_N = size(N − 1)` bits writing
`z.val` in binary, least significant bit first (`IsResidueWord`, `digest`). The book allows an
arbitrary finite `T`; fixing it is what lets a construction feed the digest to a component with
a fixed input space (hash-then-PRF, Section 7.3, needs `T` = the PRF's `{0,1}^n`; Carter–Wegman,
Section 7.4, needs `T = Z_N`), and it is enforced by a well-formedness requirement.

**Algorithm.** `H (k, m) → (t)`, deterministic, run once. It receives first the parameters:
`(1^λ, 1^ℓ, msgLens, 1^t)` for the computational notions, `(1^ℓ, msgLens, 1^t, ε)` for `ε`-UHF
and `ε`-PUF, `(1^ℓ, msgLens, N, ε)` for `ε`-DUF (`N` and the numerator and denominator of `ε` in
binary, `binary`).

**Requirements.** Every primitive has a well-formedness requirement and its security requirement.

* `DigestWellFormed` (UHF, multi-query UHF, `ε`-UHF, `ε`-PUF): `H(k, m) ∈ {0,1}^t` for every
  `k ∈ K` and `m ∈ M`. `DigestCanonical` (`ε`-DUF): `H(k, m)` is the canonical word of an element
  of `Z_N` (exactly `w_N` bits, value `< N`); so `digest` is a bijection from the possible digests
  onto `Z_N`, and `ε`-DUF compares exactly the elements of `T` that `H` outputs.
* The security games are those of the book. Messages the adversary sends must lie in `M`
  (`require`), and must be distinct where the book asks for it (in Attack Game 7.5, `m₁ ≠ m₀`).
  For the statistical notions this is no restriction: an unbounded adversary can check it.

**Modelling choices.**

* `ε` is a rational number (`eps : ℚ`), given to `H` exactly; the book's `ε` is any real. The
  statistical notions (`Pr[wins] ≤ ε`) quantify over all adversaries, even inefficient ones
  (Definitions 7.2, 7.5, 7.7). The book's "statistical UHF" (`ε` negligible) is not a separate
  primitive: it is `EpsUHF` with a small `ε`.
* In Attack Game 7.3, `δ ∈ Z_N` is sent as a word and read through `digest`.
* The XOR-DUF of Remark 7.3 (digests in `{0,1}^n` with XOR) is not formalized.

**Parameter conditions.** If `M` has fewer than two elements every notion is vacuous; `ε ≥ 1` (or
`ε < 0`) makes the statistical notions trivial (or unsatisfiable); `N ≤ 1` makes `Z_N` trivial;
a `T` with `|T| ≥ |M|` admits an injective, hence perfect, hash. The instantiation chooses
meaningful values.
-/

namespace SigabaNeo.Primitives

open SigabaNeo.DSL in
/-- A computational UHF (Definition 7.2, Attack Game 7.1) at `2^κ`. -/
sigaba primitive UHF where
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
    (m₀, m₁) ← receive
    require UHF.IsMsg (p κ).msgLens m₀ ∧ UHF.IsMsg (p κ).msgLens m₁ ∧ m₀ ≠ m₁
    k ← uniformWord (p κ).keyLen
    t₀ ← H k m₀
    t₁ ← H k m₁
    return t₀ = t₁

  requirement DigestWellFormed := Pr[WellFormed] ≤ 0
  requirement Secure := SearchHard Collision at Growth.linearExponent

end SigabaNeo.Primitives

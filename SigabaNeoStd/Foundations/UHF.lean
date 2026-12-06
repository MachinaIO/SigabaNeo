import SigabaNeoStd.Foundations.Game

/-!
# Universal, difference unpredictable and pairwise unpredictable hash functions

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Chapter 7: a keyed hash function
`H` defined over `(K, M, T)` (Definition 7.4, p. 255). Five primitives share its syntax:

* `EpsUHF p`: an **`ε`-bounded universal hash function** (Attack Game 7.1, p. 253;
  Definition 7.2, p. 254), in the equivalent form (7.1), p. 254: for all distinct
  `m₀, m₁ ∈ M`, `Pr_k[H(k, m₀) = H(k, m₁)] ≤ ε`;
* `UHF p`: a **computational UHF** (Definition 7.2, third item): Attack Game 7.1 against
  explicit adversaries;
* `MultiQueryUHF p`: a **multi-query UHF** (Attack Game 7.2 and Definition 7.3, p. 254);
* `EpsDUF p`: an **`ε`-bounded difference unpredictable function** (Attack Game 7.3, p. 268;
  Definition 7.5, pp. 268–269, in the equivalent form stated after Remark 7.3, p. 269), with
  digest space `T = Z_N`;
* `EpsPUF p`: an **`ε`-bounded pairwise unpredictable function** (Attack Game 7.5 and
  Definition 7.7, p. 275).

**Spaces.** Keys are uniform in `K = {0,1}^ℓ` (`keyLen`), as in the book (`k ←R K`). The message
space `M` is the set of words whose length lies in `msgLens`. The digest space is
`T = {0,1}^t` (`digestLen`) for the UHF and PUF notions, and `T = Z_N` (`modulus`) for an
`ε`-DUF, where an element `z ∈ Z_N` is the word of exactly `w_N = size(N − 1)` bits writing
`z.val` in binary, least significant bit first (`IsResidueWord`, `digest`). The book allows an
arbitrary finite `T`; fixing it is what lets a construction feed the digest to a component with
a fixed input space (hash-then-PRF, Section 7.3, needs `T` = the PRF's `{0,1}^n`; Carter–Wegman,
Section 7.4, needs `T = Z_N`), and it is enforced by a well-formedness proposition.

**Algorithms.**

| Algorithm | Inputs | Outputs | Randomized |
| --- | --- | --- | --- |
| `H` | `k`, `m` | `t` | no |

`H` receives first the parameters: `(1^λ, 1^ℓ, msgLens, 1^t)` for the computational notions,
`(1^ℓ, msgLens, 1^t, ε)` for `ε`-UHF and `ε`-PUF, `(1^ℓ, msgLens, N, ε)` for `ε`-DUF (`N` and the
numerator and denominator of `ε` in binary, `binary`).

**Propositions.** Every primitive has a well-formedness proposition (index `0`) and its
security proposition (index `1`).

0. `DigestWellFormed` (UHF, multi-query UHF, `ε`-UHF, `ε`-PUF): `H(k, m) ∈ {0,1}^t` for every
   `k ∈ K` and `m ∈ M`. `DigestCanonical` (`ε`-DUF): `H(k, m)` is the canonical word of an
   element of `Z_N` (exactly `w_N` bits, value `< N`) for every `k ∈ K` and `m ∈ M`; so `digest`
   is a bijection from the possible digests onto `Z_N`, and `ε`-DUF compares exactly the
   elements of `T` that `H` outputs (with non-canonical words a hash could be unpredictable as a
   word but not as a residue, and the book's "`ε`-PUF over `Z_N` is an `ε`-DUF", p. 275, would
   fail across the two definitions).
1. `EpsUHF`: for all distinct `m₀, m₁ ∈ M`, `Pr_{k ←R K}[H(k, m₀) = H(k, m₁)] ≤ ε`.
2. `ComputationalUHF` with `λ` bits (Attack Game 7.1): an adversary `A : Machine` runs on the
   parameters and outputs `encodeTuple [m₀, m₁]`; it wins if `m₀, m₁ ∈ M`, `m₀ ≠ m₁` and
   `H(k, m₀) = H(k, m₁)` for `k ←R K` (independent of `A`). For every adversary,
   `2^λ · UHFadv[A, H] ≤ cost A`.
3. `MultiQuery` with `λ` bits (Attack Game 7.2): `A : Machine` outputs `encodeTuple [m₁, …, m_s]`
   (any `s`); it wins if the `m_i` are distinct elements of `M` and `H(k, m_i) = H(k, m_j)` for
   some `i ≠ j`. For every adversary, `2^λ · MUHFadv[A, H] ≤ cost A`.
4. `EpsDUF`: for all distinct `m₀, m₁ ∈ M` and every `δ ∈ Z_N`,
   `Pr_k[H(k, m₁) − H(k, m₀) = δ] ≤ ε` (in `Z_N`).
5. `EpsPUF` (Attack Game 7.5): for every `m₀ ∈ M` and every function `f` from the answer `t₀` to
   the output `(m₁, t₁)`, `Pr_k[m₁ ∈ M ∧ m₁ ≠ m₀ ∧ H(k, m₁) = t₁ where (m₁, t₁) = f(H(k, m₀))] ≤ ε`.

**Cost.** The steps of one run of `H` at its worst case, plus its description length.

**Parameter conditions.** If `M` has fewer than two elements every notion is vacuous; `ε ≥ 1` (or
`ε < 0`) makes the statistical notions trivial (or unsatisfiable); `N ≤ 1` makes `Z_N` trivial
(and `N = 0` makes `DigestCanonical` unsatisfiable once `M ≠ ∅`); a `T` with `|T| ≥ |M|` admits
an injective, hence perfect, hash. The instantiation chooses meaningful values.

**Modelling choices.**

* `ε` is a rational number (`eps : ℚ`), given to `H` exactly; the book's `ε` is any real. The
  statistical notions quantify over all adversaries, even inefficient ones (Definitions 7.2, 7.5,
  7.7). They are stated without adversary machines: an unbounded adversary is a mixture of
  deterministic ones, so it suffices to bound the deterministic ones, which are the pairs
  `(m₀, m₁)` (UHF; this is (7.1), Exercise 7.3), the triples `(m₀, m₁, δ)` (DUF), and the pairs of a
  first query `m₀` and a function `f` (PUF). The book's "statistical UHF" (`ε` negligible) is not a
  separate primitive: it is `EpsUHF` with a small `ε`.
* Computational notions use `HardGame` with winning probability as gain.
* An `ε`-DUF reads digests in `Z_N` through `digest`; `DigestCanonical` makes every digest a
  canonical residue word, so the reduction mod `N` in `digest` is the identity. The XOR-DUF of Remark 7.3 (digests in `{0,1}^n` with XOR) is not formalized.
* `H` is deterministic, but `out1` gives a law; every evaluation of `H` in a game is a separate run.
* Outputs of the adversary that do not meet the game's requirements (not in `M`, not distinct,
  malformed) lose.
-/

namespace SigabaNeo.Foundations

open SigabaNeo

namespace UHF

/-- The binary encoding of a number, least significant bit first (`Nat.bits`). -/
def binary (n : ℕ) : List Bool := n.bits

/-- The number a word writes in binary, least significant bit first. -/
def wordVal (w : List Bool) : ℕ := w.foldr (fun b n => 2 * n + b.toNat) 0

/-- The encoding of a rational number: its sign, and the numerator's absolute value and the
denominator in binary. -/
def encRat (q : ℚ) : List Bool :=
  encodeTuple [encBit (decide (q < 0)), binary q.num.natAbs, binary q.den]

/-- The parameters of a computational (multi-query) UHF. -/
structure Params where
  /-- `λ`: the bits of security. -/
  secBits : ℕ
  /-- `ℓ`: keys are uniform in `{0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- `t`: digests lie in `T = {0,1}^t`. -/
  digestLen : ℕ

/-- The parameters of an `ε`-UHF or an `ε`-PUF. -/
structure BoundParams where
  /-- `ℓ`: keys are uniform in `{0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- `t`: digests lie in `T = {0,1}^t`. -/
  digestLen : ℕ
  /-- The bound `ε`. -/
  eps : ℚ

/-- The parameters of an `ε`-DUF. -/
structure DUFParams where
  /-- `ℓ`: keys are uniform in `{0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ
  /-- `N`: the digest space is `Z_N`. -/
  modulus : ℕ
  /-- The bound `ε`. -/
  eps : ℚ

/-- The algorithm `H` (`0`). -/
abbrev Alg := Fin 1

/-- `H`, the algorithm `0`. -/
def Alg.hash : Alg := 0

/-- The signature of `H`. -/
def sig (_ : Alg) : AlgSig :=
  { name := "H", inputs := ["k", "m"], outputs := ["t"], randomized := false }

/-- The encoded parameters of a computational UHF: `(1^λ, 1^ℓ, msgLens, 1^t)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens, unary p.digestLen]

/-- The encoded parameters of an `ε`-UHF or `ε`-PUF: `(1^ℓ, msgLens, 1^t, ε)`. -/
def boundParamsWord (p : BoundParams) : List Bool :=
  encodeTuple [unary p.keyLen, encFinset p.msgLens, unary p.digestLen, encRat p.eps]

/-- The encoded parameters of an `ε`-DUF: `(1^ℓ, msgLens, N, ε)`. -/
def dufParamsWord (p : DUFParams) : List Bool :=
  encodeTuple [unary p.keyLen, encFinset p.msgLens, binary p.modulus, encRat p.eps]

/-- `m` is a message: its length is in `lens`. -/
abbrev IsMsg (lens : Finset ℕ) (m : List Bool) : Prop := HasLen lens m

/-- `H(k, m)` with the encoded parameters `pw`: the law of the digest (a point mass). -/
noncomputable def hash (impl : Impl sig) (pw k m : List Bool) : PMF (List Bool) :=
  out1 impl Alg.hash pw [k, m]

/-- `H` maps `K × M` into `{0,1}^t` (with the encoded parameters `pw`). -/
def DigestWellFormed (impl : Impl sig) (pw : List Bool) (keyLen digestLen : ℕ)
    (msgLens : Finset ℕ) : Prop :=
  ∀ k m : List Bool, k.length = keyLen → IsMsg msgLens m →
    prob (hash impl pw k m) (fun t => t.length = digestLen) = 1

/-- The law of the event `H(k, m₀) = H(k, m₁)` for `k ←R {0,1}^ℓ`. -/
noncomputable def collisionLaw (impl : Impl sig) (pw : List Bool) (keyLen : ℕ)
    (m₀ m₁ : List Bool) : PMF Bool :=
  (uniformWord keyLen).bind fun k =>
    (hash impl pw k m₀).bind fun t₀ => (hash impl pw k m₁).map fun t₁ => decide (t₀ = t₁)

/-! ### `ε`-UHF (Definition 7.2, form (7.1)) -/

/-- `ε`-UHF: every pair of distinct messages collides with probability at most `ε`. -/
def EpsUHF (p : BoundParams) (impl : Impl sig) : Prop :=
  ∀ m₀ m₁ : List Bool, IsMsg p.msgLens m₀ → IsMsg p.msgLens m₁ → m₀ ≠ m₁ →
    prob (collisionLaw impl (boundParamsWord p) p.keyLen m₀ m₁) (fun b => b = true) ≤ (p.eps : ℝ)

/-! ### Computational UHF (Attack Game 7.1) -/

open Classical in
/-- Whether the adversary's output `w` (a word `encodeTuple [m₀, m₁]`) wins against the key `k`. -/
noncomputable def uhfWins (p : Params) (impl : Impl sig) (k w : List Bool) : PMF Bool :=
  match decodeArgs 2 w with
  | some [m₀, m₁] =>
    if IsMsg p.msgLens m₀ ∧ IsMsg p.msgLens m₁ ∧ m₀ ≠ m₁ then
      (hash impl (paramsWord p) k m₀).bind fun t₀ =>
        (hash impl (paramsWord p) k m₁).map fun t₁ => decide (t₀ = t₁)
    else PMF.pure false
  | _ => PMF.pure false

/-- Attack Game 7.1: `k ←R K`, the adversary runs on `(1^λ, 1^ℓ, msgLens)`; the law of the event
"`A` wins". -/
noncomputable def uhfExp (p : Params) (impl : Impl sig) (A : Machine) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k => (A.run (paramsWord p)).bind (uhfWins p impl k)

/-- Computational UHF with `λ` bits: every adversary has `cost / UHFadv ≥ 2^λ`. -/
def ComputationalUHF (p : ℕ → Params) (impl : ℕ → Impl sig) (target : Growth) : Prop :=
  HardGame (fun n (A : Machine) => prob (uhfExp (p n) (impl n) A) (fun b => b = true)) target

/-! ### Multi-query UHF (Attack Game 7.2) -/

open Classical in
/-- The list of words a word encodes as a tuple of any length (`encodeTuple`), if it encodes
one. -/
noncomputable def decodeList (w : List Bool) : Option (List (List Bool)) :=
  if h : ∃ xs : List (List Bool), encodeTuple xs = w then some (Classical.choose h) else none

open Classical in
/-- Whether the adversary's output `w` (a word `encodeTuple [m₁, …, m_s]`) wins against the key
`k`: the messages are distinct elements of `M` and two of them collide. The digests are those of
one run of `H` on each message. -/
noncomputable def muhfWins (p : Params) (impl : Impl sig) (k w : List Bool) : PMF Bool :=
  match decodeList w with
  | some ms =>
    if (∀ m ∈ ms, IsMsg p.msgLens m) ∧ ms.Nodup then
      (ms.mapM fun m => hash impl (paramsWord p) k m).map fun ts => decide ¬ ts.Nodup
    else PMF.pure false
  | none => PMF.pure false

/-- Attack Game 7.2: the law of the event "`A` wins". -/
noncomputable def muhfExp (p : Params) (impl : Impl sig) (A : Machine) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k => (A.run (paramsWord p)).bind (muhfWins p impl k)

/-- Multi-query UHF with `λ` bits (Definition 7.3): every adversary has
`cost / MUHFadv ≥ 2^λ`. -/
def MultiQuery (p : ℕ → Params) (impl : ℕ → Impl sig) (target : Growth) : Prop :=
  HardGame (fun n (A : Machine) => prob (muhfExp (p n) (impl n) A) (fun b => b = true)) target

/-! ### `ε`-DUF (Definition 7.5) -/

/-- The element of `Z_N` a digest word stands for: the residue of the number it writes. -/
def digest (N : ℕ) (w : List Bool) : ZMod N := (wordVal w : ZMod N)

/-- `w_N = size(N − 1)`: the number of bits of the canonical word of an element of `Z_N`. -/
def residueWidth (N : ℕ) : ℕ := (N - 1).size

/-- `w` is the canonical word of an element of `Z_N`: exactly `w_N` bits, least significant bit
first, writing a number below `N`. -/
def IsResidueWord (N : ℕ) (w : List Bool) : Prop :=
  w.length = residueWidth N ∧ wordVal w < N

/-- Every digest is a canonical word of an element of `Z_N`. -/
def DigestCanonical (p : DUFParams) (impl : Impl sig) : Prop :=
  ∀ k m : List Bool, k.length = p.keyLen → IsMsg p.msgLens m →
    prob (hash impl (dufParamsWord p) k m) (IsResidueWord p.modulus) = 1

open Classical in
/-- The law of the event `H(k, m₁) − H(k, m₀) = δ` in `Z_N` for `k ←R {0,1}^ℓ`. -/
noncomputable def differenceLaw (p : DUFParams) (impl : Impl sig) (m₀ m₁ : List Bool)
    (δ : ZMod p.modulus) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (hash impl (dufParamsWord p) k m₀).bind fun t₀ =>
      (hash impl (dufParamsWord p) k m₁).map fun t₁ =>
        decide (digest p.modulus t₁ - digest p.modulus t₀ = δ)

/-- `ε`-DUF: for all distinct messages and every `δ ∈ Z_N`, the difference of the digests is `δ`
with probability at most `ε`. -/
def EpsDUF (p : DUFParams) (impl : Impl sig) : Prop :=
  ∀ m₀ m₁ : List Bool, IsMsg p.msgLens m₀ → IsMsg p.msgLens m₁ → m₀ ≠ m₁ →
    ∀ δ : ZMod p.modulus, prob (differenceLaw p impl m₀ m₁ δ) (fun b => b = true) ≤ (p.eps : ℝ)

/-! ### `ε`-PUF (Attack Game 7.5, Definition 7.7) -/

open Classical in
/-- The law of the event "the adversary `(m₀, f)` wins Attack Game 7.5": it queries `m₀`, receives
`t₀ = H(k, m₀)` and outputs `(m₁, t₁) = f(t₀)`; it wins if `m₁ ∈ M`, `m₁ ≠ m₀` and
`t₁ = H(k, m₁)`. -/
noncomputable def pufLaw (p : BoundParams) (impl : Impl sig) (m₀ : List Bool)
    (f : List Bool → List Bool × List Bool) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (hash impl (boundParamsWord p) k m₀).bind fun t₀ =>
      (hash impl (boundParamsWord p) k (f t₀).1).map fun t₁ =>
        decide (IsMsg p.msgLens (f t₀).1 ∧ (f t₀).1 ≠ m₀ ∧ t₁ = (f t₀).2)

/-- `ε`-PUF: every (unbounded, deterministic) adversary wins Attack Game 7.5 with probability at
most `ε`. -/
def EpsPUF (p : BoundParams) (impl : Impl sig) : Prop :=
  ∀ m₀ : List Bool, IsMsg p.msgLens m₀ → ∀ f : List Bool → List Bool × List Bool,
    prob (pufLaw p impl m₀ f) (fun b => b = true) ≤ (p.eps : ℝ)

/-- The cost: one run of `H` at its worst-case steps, plus its description length. -/
def cost (impl : Impl sig) : ℕ :=
  (impl.machine Alg.hash).time + (impl.machine Alg.hash).descLen

/-! ### Sanity -/

/-- The probability of `true` under a point mass at `true` is `1`. -/
theorem prob_pure_true : prob (PMF.pure true) (fun b => b = true) = 1 := by
  unfold prob
  rw [PMF.toOuterMeasure_pure_apply]
  simp

/-- An `ε`-UHF with `ε < 1` has no pair of distinct messages that collide under every key: for
instance a hash that ignores its message is not one, once `M` has two elements. -/
theorem not_epsUHF_of_sure_collision (p : BoundParams) (impl : Impl sig) (m₀ m₁ : List Bool)
    (h₀ : IsMsg p.msgLens m₀) (h₁ : IsMsg p.msgLens m₁) (hne : m₀ ≠ m₁)
    (hcol : collisionLaw impl (boundParamsWord p) p.keyLen m₀ m₁ = PMF.pure true)
    (heps : p.eps < 1) : ¬ EpsUHF p impl := by
  intro hU
  have h := hU m₀ m₁ h₀ h₁ hne
  rw [hcol, prob_pure_true] at h
  have : ((p.eps : ℚ) : ℝ) < 1 := by exact_mod_cast heps
  linarith

/-- On canonical residue words `digest` is injective: two canonical digests that stand for the
same element of `Z_N` are the same number, so `ε`-DUF compares the digests themselves. -/
theorem wordVal_eq_of_digest_eq (N : ℕ) (w w' : List Bool) (hw : IsResidueWord N w)
    (hw' : IsResidueWord N w') (h : digest N w = digest N w') : wordVal w = wordVal w' := by
  unfold digest at h
  have := (ZMod.natCast_eq_natCast_iff' (wordVal w) (wordVal w') N).mp h
  rwa [Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt hw'.2] at this

end UHF

/-- An `ε`-bounded universal hash function (Definition 7.2) at the parameters `p`: digests in
`{0,1}^t` (`0`) and `ε`-universality (`1`). -/
def EpsUHF (p : ℕ → UHF.BoundParams) : Primitive where
  encodeParams n := UHF.boundParamsWord (p n)
  Alg := UHF.Alg
  sig := UHF.sig
  PropIndex := Fin 2
  target := Growth.linearExponent
  prop i _ impl := ∀ n, if i = 0 then
      UHF.DigestWellFormed (impl n) (UHF.boundParamsWord (p n)) (p n).keyLen (p n).digestLen (p n).msgLens
    else UHF.EpsUHF (p n) (impl n)
  cost _ impl := UHF.cost impl

/-- A computational UHF (Definition 7.2) at the parameters `p`: digests in `{0,1}^t` (`0`) and
security (`1`). -/
def UHF (p : ℕ → UHF.Params) : Primitive where
  encodeParams n := UHF.paramsWord (p n)
  Alg := UHF.Alg
  sig := UHF.sig
  PropIndex := Fin 2
  target := Growth.linearExponent
  prop i t impl := if i = 0 then ∀ n, UHF.DigestWellFormed (impl n) (UHF.paramsWord (p n)) (p n).keyLen (p n).digestLen (p n).msgLens
    else UHF.ComputationalUHF p impl t
  cost _ impl := UHF.cost impl

/-- A multi-query UHF (Definition 7.3) at the parameters `p`: digests in `{0,1}^t` (`0`) and
security (`1`). -/
def MultiQueryUHF (p : ℕ → UHF.Params) : Primitive where
  encodeParams n := UHF.paramsWord (p n)
  Alg := UHF.Alg
  sig := UHF.sig
  PropIndex := Fin 2
  target := Growth.linearExponent
  prop i t impl := if i = 0 then ∀ n, UHF.DigestWellFormed (impl n) (UHF.paramsWord (p n)) (p n).keyLen (p n).digestLen (p n).msgLens
    else UHF.MultiQuery p impl t
  cost _ impl := UHF.cost impl

/-- An `ε`-bounded difference unpredictable function (Definition 7.5) over `Z_N` at the
parameters `p`: canonical digests in `Z_N` (`0`) and `ε`-difference unpredictability (`1`). -/
def EpsDUF (p : ℕ → UHF.DUFParams) : Primitive where
  encodeParams n := UHF.dufParamsWord (p n)
  Alg := UHF.Alg
  sig := UHF.sig
  PropIndex := Fin 2
  target := Growth.linearExponent
  prop i _ impl := ∀ n, if i = 0 then UHF.DigestCanonical (p n) (impl n) else UHF.EpsDUF (p n) (impl n)
  cost _ impl := UHF.cost impl

/-- An `ε`-bounded pairwise unpredictable function (Definition 7.7) at the parameters `p`: digests
in `{0,1}^t` (`0`) and `ε`-pairwise unpredictability (`1`). -/
def EpsPUF (p : ℕ → UHF.BoundParams) : Primitive where
  encodeParams n := UHF.boundParamsWord (p n)
  Alg := UHF.Alg
  sig := UHF.sig
  PropIndex := Fin 2
  target := Growth.linearExponent
  prop i _ impl := ∀ n, if i = 0 then
      UHF.DigestWellFormed (impl n) (UHF.boundParamsWord (p n)) (p n).keyLen (p n).digestLen (p n).msgLens
    else UHF.EpsPUF (p n) (impl n)
  cost _ impl := UHF.cost impl

end SigabaNeo.Foundations

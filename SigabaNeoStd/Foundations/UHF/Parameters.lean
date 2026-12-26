import SigabaNeoStd.Foundations.Game
import SigabaNeoDSL

namespace SigabaNeo.Foundations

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

/-- The encoded parameters of a computational UHF: `(1^λ, 1^ℓ, msgLens, 1^t)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens, unary p.digestLen]

/-- The encoded parameters of an `ε`-UHF or `ε`-PUF: `(1^ℓ, msgLens, 1^t, ε)`. -/
def boundParamsWord (p : BoundParams) : List Bool :=
  encodeTuple [unary p.keyLen, encFinset p.msgLens, unary p.digestLen, encRat p.eps]

/-- The encoded parameters of an `ε`-DUF: `(1^ℓ, msgLens, N, ε)`. -/
def dufParamsWord (p : DUFParams) : List Bool :=
  encodeTuple [unary p.keyLen, encFinset p.msgLens, binary p.modulus, encRat p.eps]

/-- `k` is a key: a word of `ℓ` bits. -/
abbrev IsKey (keyLen : ℕ) (k : List Bool) : Prop := k.length = keyLen

/-- `m` is a message: its length is in `lens`. -/
abbrev IsMsg (lens : Finset ℕ) (m : List Bool) : Prop := HasLen lens m

/-- The element of `Z_N` a digest word stands for: the residue of the number it writes. -/
def digest (N : ℕ) (w : List Bool) : ZMod N := (wordVal w : ZMod N)

/-- `w_N = size(N − 1)`: the number of bits of the canonical word of an element of `Z_N`. -/
def residueWidth (N : ℕ) : ℕ := (N - 1).size

/-- `w` is the canonical word of an element of `Z_N`: exactly `w_N` bits, least significant bit
first, writing a number below `N`. -/
def IsResidueWord (N : ℕ) (w : List Bool) : Prop :=
  w.length = residueWidth N ∧ wordVal w < N

/-- On canonical residue words `digest` is injective: two canonical digests that stand for the
same element of `Z_N` are the same number, so `ε`-DUF compares the digests themselves. -/
theorem wordVal_eq_of_digest_eq (N : ℕ) (w w' : List Bool) (hw : IsResidueWord N w)
    (hw' : IsResidueWord N w') (h : digest N w = digest N w') : wordVal w = wordVal w' := by
  unfold digest at h
  have := (ZMod.natCast_eq_natCast_iff' (wordVal w) (wordVal w') N).mp h
  rwa [Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt hw'.2] at this

end UHF

end SigabaNeo.Foundations

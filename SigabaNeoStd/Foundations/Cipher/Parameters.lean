import SigabaNeoStd.Foundations.Game
import SigabaNeoDSL

namespace SigabaNeo.Foundations

namespace Cipher

/-- The parameters of a cipher. -/
structure Params where
  /-- `λ`: the bits of security of semantic security. -/
  secBits : ℕ
  /-- `ℓ`: keys are uniform in `{0,1}^ℓ`. -/
  keyLen : ℕ
  /-- The message space: the words whose length is in `msgLens`. -/
  msgLens : Finset ℕ

/-- The encoded parameters given to every algorithm: `(1^λ, 1^ℓ, msgLens)`. -/
def paramsWord (p : Params) : List Bool :=
  encodeTuple [unary p.secBits, unary p.keyLen, encFinset p.msgLens]

/-- `k` is a key: a word of `ℓ` bits. -/
def IsKey (p : Params) (k : List Bool) : Prop := k.length = p.keyLen

/-- `m` is a message: its length is in `msgLens`. -/
def IsMsg (p : Params) (m : List Bool) : Prop := HasLen p.msgLens m

instance (p : Params) (m : List Bool) : Decidable (IsMsg p m) :=
  inferInstanceAs (Decidable (HasLen p.msgLens m))

end Cipher

end SigabaNeo.Foundations

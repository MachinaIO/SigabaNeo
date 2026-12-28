import SigabaNeoStd.Primitives.PredicateEncryption

/-!
# The universe and the channels of the attribute-hiding experiment

The data the attribute-hiding experiment of `PredicateEncryption` is written over, independent of
any implementation: the attribute universe and the message space with their bit encodings
(`Universe`, whose `HasBits` instances are the encodings), the three channels on which the
adversary talks to the experiment (`selectOp`, `keyGenOp`, `challengeOp`), and reading an element
back from a word (`decode`).

* `selectOp` (steps 1–2): the adversary writes `x`; the experiment runs `setup` and answers `mpk`.
* `keyGenOp` (steps 3, 5): it writes `C`; the experiment answers `keyGen(msk, C)`.
* `challengeOp` (steps 3–4): it writes `μ`; the experiment answers the challenge.
-/

namespace AdvancedCryptography

open SigabaNeo

namespace PE

/-- The experiment's attributes, messages, encodings and public description. -/
structure Universe where
  /-- The attribute universe `X`. -/
  Attr : Type
  /-- The message space `M`. -/
  Msg : Type
  /-- The encoding of attributes. -/
  encAttr : Attr ↪ List Bool
  /-- The encoding of messages. -/
  encMsg : Msg ↪ List Bool
  /-- The description given to the algorithms. -/
  desc : List Bool

instance (U : Universe) : SigabaNeo.DSL.HasBits U.Attr := ⟨U.encAttr⟩
instance (U : Universe) : SigabaNeo.DSL.HasBits U.Msg := ⟨U.encMsg⟩

/-- The channel on which the adversary chooses the attribute `x` (answered with `mpk`). -/
def selectOp : Fin 3 := 0
/-- The key generation oracle `keyGen(msk, ·)`. -/
def keyGenOp : Fin 3 := 1
/-- The channel on which the adversary chooses the message `μ` (answered with the challenge). -/
def challengeOp : Fin 3 := 2

open Classical in
/-- The element a word encodes, if any. -/
noncomputable def decode {α : Type} (e : α ↪ List Bool) (w : List Bool) : Option α :=
  if h : ∃ a, e a = w then some (Classical.choose h) else none

/-- The encoding of an optional element: empty for none, `true` before the element otherwise. -/
def encOpt {α : Type} (e : α ↪ List Bool) : Option α → List Bool
  | none => []
  | some a => true :: e a

end PE

end AdvancedCryptography

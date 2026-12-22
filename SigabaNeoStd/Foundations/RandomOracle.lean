import SigabaNeoDSL

/-!
# The random oracle

`RandomOracle ℓ` is an oracle a problem may let submissions use: a public algorithm `Hash` with
`ℓ κ`-bit outputs, and a private algorithm `Program` that only the simulators of existential
claims may call. Its properties say what every family of implementations must satisfy: answering
like a lazily sampled table (`Random`), also when the table may be programmed at points not yet
queried (`Programmable`). Each query costs `κ` plus its length.
-/

namespace SigabaNeo.Foundations

open SigabaNeo.DSL

/-- A random oracle with `ℓ κ`-bit outputs, programmable by simulators. -/
sigaba oracle RandomOracle where
  slots
    ℓ : ℕ → ℕ

  public algorithms
    Hash    (x : α) → (h : BitVec (ℓ κ))
  private algorithms
    Program (x : α, h : BitVec (ℓ κ)) → (ok : Bool)

  cost
    Hash    := κ + |x|
    Program := κ + |x|

  game Lazy (isReal : Bool) :=
    var T : Bits ⇀ BitVec (ℓ κ) := ∅
    oracle H (x : Bits) :=
      if isReal then Hash x
      else match T x with
        | some h => h
        | none => h ← $ BitVec (ℓ κ); T x := h; h

  game LazyProgrammable (isReal : Bool) :=
    var T : Bits ⇀ BitVec (ℓ κ) := ∅
    oracle H (x : Bits) :=
      if isReal then Hash x
      else match T x with
        | some h => h
        | none => h ← $ BitVec (ℓ κ); T x := h; h
    oracle P (x : Bits, h : BitVec (ℓ κ)) :=
      if isReal then Program x h
      else if (T x).isSome then false
      else T x := h; true

  property Random       := Adv[Lazy] = 0
  property Programmable := Adv[LazyProgrammable] = 0

end SigabaNeo.Foundations

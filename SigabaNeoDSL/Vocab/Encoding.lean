import SigabaNeo.Trusted.Primitive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Encodings

Every value a game exchanges with the adversary, or passes to and from an algorithm, is a bit
string. A type carries its encoding through the class `Encoding`: an injective map to `List Bool`.
Decoding is its partial inverse (`Encoding.decode`).

Instances: `Word` (itself), `Unit`, `Bool`, `ℕ` (binary, least significant bit first), `Fin k`,
`ZMod q` (`q ≠ 0`), products, lists, options, `Fin k → α` and matrices. Products, lists and
functions are encoded with the core's tuple encoding `encodeTuple`.
-/

namespace SigabaNeo.DSL

open Turing.MultiTapeTM

/-- A bit string. -/
abbrev Word := List Bool

/-- The encoding of a type as bit strings. -/
class Encoding (α : Type) where
  /-- The injective encoding. -/
  enc : α ↪ Word

namespace Encoding

variable {α β : Type}

/-- The encoding of a value. -/
def encode [Encoding α] (a : α) : Word := enc a

theorem encode_injective [Encoding α] : Function.Injective (encode (α := α)) := enc.injective

open Classical in
/-- The value a word encodes, if any. -/
noncomputable def decode [Encoding α] (w : Word) : Option α :=
  if h : ∃ a : α, encode a = w then some (Classical.choose h) else none

@[simp] theorem decode_encode [Encoding α] (a : α) : decode (encode a) = some a := by
  have h : ∃ b : α, encode b = encode a := ⟨a, rfl⟩
  unfold decode
  rw [dite_eq_left h]
  exact congrArg some (encode_injective (Classical.choose_spec h))

theorem decode_eq_some [Encoding α] {w : Word} {a : α} : decode w = some a ↔ encode a = w := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · cases h; exact Classical.choose_spec ‹∃ a : α, encode a = w›
    · cases h
  · rintro rfl; exact decode_encode a

/-! ### Instances -/

instance : Encoding Word := ⟨Function.Embedding.refl _⟩

instance : Encoding Unit := ⟨⟨fun _ => [], fun _ _ _ => rfl⟩⟩

instance : Encoding Bool := ⟨⟨fun b => [b], fun _ _ h => by simpa using h⟩⟩

instance : Encoding ℕ := ⟨encNat⟩

instance {k : ℕ} : Encoding (Fin k) :=
  ⟨⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩⟩

instance {q : ℕ} [NeZero q] : Encoding (ZMod q) :=
  ⟨⟨fun x => encNat x.val, fun _ _ h => ZMod.val_injective q (encNat.injective h)⟩⟩

instance [Encoding α] [Encoding β] : Encoding (α × β) :=
  ⟨⟨fun p => encodeTuple [encode p.1, encode p.2], fun p p' h => by
    have h' := encodeTuple_injective h
    simp only [List.cons.injEq, and_true] at h'
    exact Prod.ext (encode_injective h'.1) (encode_injective h'.2)⟩⟩

instance [Encoding α] : Encoding (List α) :=
  ⟨⟨fun l => encodeTuple (l.map encode), fun _ _ h =>
    List.map_injective_iff.mpr encode_injective (encodeTuple_injective h)⟩⟩

instance [Encoding α] : Encoding (Option α) :=
  ⟨⟨fun o => encodeTuple (o.toList.map encode), fun o o' h => by
    have h' := encodeTuple_injective h
    cases o <;> cases o' <;> simp_all [encode_injective.eq_iff]⟩⟩

instance {k : ℕ} [Encoding α] : Encoding (Fin k → α) :=
  ⟨⟨fun f => encodeTuple (List.ofFn fun i => encode (f i)), fun f f' h => by
    have h' := List.ofFn_injective (encodeTuple_injective h)
    funext i
    exact encode_injective (congrFun h' i)⟩⟩

instance {m k : ℕ} [Encoding α] : Encoding (Matrix (Fin m) (Fin k) α) :=
  inferInstanceAs (Encoding (Fin m → Fin k → α))

end Encoding

export Encoding (encode decode)

end SigabaNeo.DSL

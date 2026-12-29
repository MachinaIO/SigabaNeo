import SigabaNeo.Trusted.Primitive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Bits (docs/DSL.md, §2)

Algorithms and adversaries are circuit programs over words, so everything they exchange is a bit string, of
type `Bits`. A type `α` with an instance `HasBits α` has an injective `bits : α → Bits` and its
partial inverse `fromBits : Bits → Option α`.

Instances: `Bits` (itself), `Unit`, `Bool`, `ℕ` (binary, least significant bit first), `Unary`
(`1^q`), `Fin k`, `ZMod q` (`q ≠ 0`), `BitVec k`, products, lists, options, `Fin k → α`, matrices
and partial maps (`α ⇀ β`). Products, lists and functions use the core's tuple encoding
`encodeTuple`.

A **function class** `FunctionClass X Y` (§3.3) is a type of descriptions with bits and what each
description means, a function `X → Y`. A value `C` of a function-class slot is a description; in
scripts `C x` is its meaning at `x`.
-/

namespace SigabaNeo.DSL

open Turing.MultiTapeTM

/-- A bit string. -/
abbrev Bits := List Bool

/-- Bits of a type: an injective map to bit strings. -/
class HasBits (α : Type) where
  /-- The injective map. -/
  enc : α ↪ Bits

namespace HasBits

variable {α β : Type}

/-- The bits of a value. -/
def bits [HasBits α] (a : α) : Bits := enc a

theorem bits_injective [HasBits α] : Function.Injective (bits (α := α)) := enc.injective

open Classical in
/-- The value whose bits are `w`, if any. -/
noncomputable def fromBits [HasBits α] (w : Bits) : Option α :=
  if h : ∃ a : α, bits a = w then some (Classical.choose h) else none

@[simp] theorem fromBits_bits [HasBits α] (a : α) : fromBits (bits a) = some a := by
  have h : ∃ b : α, bits b = bits a := ⟨a, rfl⟩
  unfold fromBits
  rw [dite_eq_left h]
  exact congrArg some (bits_injective (Classical.choose_spec h))

theorem fromBits_eq_some [HasBits α] {w : Bits} {a : α} : fromBits w = some a ↔ bits a = w := by
  constructor
  · intro h
    unfold fromBits at h
    split at h
    · cases h; exact Classical.choose_spec ‹∃ a : α, bits a = w›
    · cases h
  · rintro rfl; exact fromBits_bits a

/-! ### Instances -/

/-- Bit strings are their own bits (preferred over the list instance). -/
instance (priority := high) instHasBitsBits : HasBits Bits := ⟨Function.Embedding.refl _⟩

@[simp] theorem bits_bits (w : Bits) : bits w = w := rfl

instance : HasBits Unit := ⟨⟨fun _ => [], fun _ _ _ => rfl⟩⟩

instance : HasBits Bool := ⟨⟨fun b => [b], fun _ _ h => by simpa using h⟩⟩

instance : HasBits ℕ := ⟨encNat⟩

instance {k : ℕ} : HasBits (Fin k) :=
  ⟨⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩⟩

instance {q : ℕ} [NeZero q] : HasBits (ZMod q) :=
  ⟨⟨fun x => encNat x.val, fun _ _ h => ZMod.val_injective q (encNat.injective h)⟩⟩

instance {k : ℕ} : HasBits (BitVec k) :=
  ⟨⟨fun v => List.ofFn fun i => v.getLsbD i, fun v v' h => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrFun (List.ofFn_injective h) ⟨i, hi⟩
    simpa using this⟩⟩

/-- `BitVec k` is finite (for drawing uniformly). -/
instance {k : ℕ} : Fintype (BitVec k) :=
  Fintype.ofEquiv (Fin (2 ^ k)) ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

instance {k : ℕ} : Nonempty (BitVec k) := ⟨0#k⟩

instance [HasBits α] [HasBits β] : HasBits (α × β) :=
  ⟨⟨fun p => encodeTuple [bits p.1, bits p.2], fun p p' h => by
    have h' := encodeTuple_injective h
    simp only [List.cons.injEq, and_true] at h'
    exact Prod.ext (bits_injective h'.1) (bits_injective h'.2)⟩⟩

instance [HasBits α] : HasBits (List α) :=
  ⟨⟨fun l => encodeTuple (l.map bits), fun _ _ h =>
    List.map_injective_iff.mpr bits_injective (encodeTuple_injective h)⟩⟩

instance [HasBits α] : HasBits (Option α) :=
  ⟨⟨fun o => encodeTuple (o.toList.map bits), fun o o' h => by
    have h' := encodeTuple_injective h
    cases o <;> cases o' <;> simp_all [bits_injective.eq_iff]⟩⟩

instance {k : ℕ} [HasBits α] : HasBits (Fin k → α) :=
  ⟨⟨fun f => encodeTuple (List.ofFn fun i => bits (f i)), fun f f' h => by
    have h' := List.ofFn_injective (encodeTuple_injective h)
    funext i
    exact bits_injective (congrFun h' i)⟩⟩

instance {m k : ℕ} [HasBits α] : HasBits (Matrix (Fin m) (Fin k) α) :=
  inferInstanceAs (HasBits (Fin m → Fin k → α))

end HasBits

export HasBits (bits fromBits)

/-! ### Size parameters -/

/-- A size parameter passed to algorithms (§2.4): its bits are `1^q`, so that an algorithm's
input length accounts for it. -/
structure Unary where
  /-- The size. -/
  val : ℕ
  deriving DecidableEq

/-- `1^q`. -/
def unary (q : ℕ) : Unary := ⟨q⟩

instance : HasBits Unary := ⟨⟨fun u => List.replicate u.val true, fun u u' h => by
  cases u; cases u'
  have := congrArg List.length h
  simp only [List.length_replicate] at this
  rw [this]⟩⟩

@[simp] theorem bits_unary (q : ℕ) : bits (unary q) = List.replicate q true := rfl

/-! ### Partial maps -/

/-- A finite partial map `α ⇀ β` (a game variable, §4.3): the entries set so far, latest first. -/
structure PartialMap (α β : Type) where
  /-- The entries, latest first. -/
  entries : List (α × β) := []

/-- `α ⇀ β`: a finite partial map. -/
infixr:25 " ⇀ " => PartialMap

namespace PartialMap

variable {α β : Type}

instance : EmptyCollection (α ⇀ β) := ⟨⟨[]⟩⟩

/-- The value at `a`, if set. -/
def get [DecidableEq α] (m : α ⇀ β) (a : α) : Option β := m.entries.lookup a

/-- Set the value at `a`. -/
def set (m : α ⇀ β) (a : α) (b : β) : α ⇀ β := ⟨(a, b) :: m.entries⟩

instance [DecidableEq α] : CoeFun (α ⇀ β) (fun _ => α → Option β) := ⟨get⟩

instance [HasBits α] [HasBits β] : HasBits (α ⇀ β) :=
  ⟨⟨fun m => bits m.entries, fun m m' h => by
    cases m; cases m'
    simpa using HasBits.bits_injective h⟩⟩

@[simp] theorem get_set [DecidableEq α] (m : α ⇀ β) (a : α) (b : β) :
    (m.set a b) a = some b := by
  simp [get, set]

theorem get_set_ne [DecidableEq α] (m : α ⇀ β) {a a' : α} (b : β) (h : a' ≠ a) :
    (m.set a b) a' = m a' := by
  have : (a' == a) = false := by simpa using h
  simp [get, set, List.lookup, this]

@[simp] theorem get_empty [DecidableEq α] (a : α) : (∅ : α ⇀ β) a = none := rfl

end PartialMap

/-! ### Function classes -/

/-- A class of functions `X → Y`, given by descriptions (§3.3): `Desc` is the type of
descriptions (inputs of algorithms), `eval` what each description means. -/
structure FunctionClass (X Y : Type) where
  /-- The descriptions. -/
  Desc : Type
  [hasBits : HasBits Desc]
  /-- The function each description means. -/
  eval : Desc → X → Y

attribute [instance] FunctionClass.hasBits

/-- A description of a class, applied to an argument, is its meaning. -/
instance {X Y : Type} {F : FunctionClass X Y} : CoeFun F.Desc (fun _ => X → Y) := ⟨F.eval⟩

/-- Maximum encoded bit length of values of type `X` (e.g. `b` for `BitVec b`). -/
noncomputable def bitWidth (X : Type) [HasBits X] : ℕ := ⨆ x : X, (bits x).length

end SigabaNeo.DSL

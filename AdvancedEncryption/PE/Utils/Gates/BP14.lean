import PE.BranchingProgram
import PE.Utils.BranchingProgram.Byte

/-!
# Branching programs with 14-bit states and 8-bit symbols

The predicate class of the dual-use implementation (`PE/RingBTVW`), in the concrete form its
proofs use: branching programs of 16 steps on 14-bit states (`State`, the problem's `ProgState`)
over 8-bit symbols (`BP`, `run`, `output`), the 128-bit attribute as 16 symbols (`Attr`,
`encAttr`), and the universe `bpUniverse`. This agrees with
`PE.BranchingProgram.univ w8` field by field. In particular,
the attributes, messages, encodings and description are definitionally those of `univ w8`, and a
`Program w8` is a `BP` with the same tables (`PE/RingBTVW/Relaxed.lean`).
-/

namespace AdvancedEncryption.PE.BranchingProgram

open SigabaNeo

/-! ### The attribute -/

/-- A 14-bit state. -/
abbrev State := Fin (2 ^ 14)

theorem state_eq : State = ProgState := rfl

/-- An attribute: 16 symbols. -/
abbrev Attr := Fin 16 → Sym

/-- The 128 bits of an attribute: symbol 0 first. -/
def encAttr : Attr ↪ List Bool where
  toFun x := (List.ofFn x).flatMap symBits
  inj' _ _ h := List.ofFn_injective (flatMap_symBits_injective h)

/-! ### Branching programs -/

/-- A branching program: 15 transition tables and an output table. -/
structure BP where
  /-- The transition table of step `i`. -/
  step : Fin 15 → State → Sym → State
  /-- The output table. -/
  out : State → Sym → Bool

/-- The state before the last step: `z₀ = 0`, `z_{i+1} = step i z_i x_i`. -/
def run (F : BP) (x : Attr) : State :=
  Fin.foldl 15 (fun z i => F.step i z (x i.castSucc)) 0

/-- The output bit `F(x)`: the last table at `(z₁₅, x₁₅)`. -/
def output (F : BP) (x : Attr) : Bool := F.out (run F x) (x (Fin.last 15))

/-! ### The universe -/

/-- The fixed experiment uses 128-bit attributes and one-bit messages. -/
def bpUniverse : Universe where
  Attr := Attr
  Msg := Bool
  encAttr := encAttr
  encMsg := encMsg
  desc := []

/-! ### Checks of the definition -/

theorem length_encAttr (x : Attr) : (encAttr x).length = 128 := by
  show ((List.ofFn x).flatMap symBits).length = 128
  rw [List.length_flatMap]
  simp [length_symBits]

end AdvancedEncryption.PE.BranchingProgram

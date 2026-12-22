import PE.GrowingBranchingProgram
import PE.GrowingBranchingPadding
import SigabaNeoStd.Lattices.CircularRingLWE

/-! # Predicate encryption for growing branching programs

The width is a positive constant, common to all layers and sizes. The program reads
one fresh byte per layer. Both submissions use the canonical transition-table encoding.
`exists_program_of_le_width` also covers programs of smaller positive width.
The problem names two assumption families. Each dependency selects one schedule,
including the parameters and the initial strength used at that shape.
-/

namespace AdvancedEncryption.PE.BranchingProgram.Growing

open SigabaNeo SigabaNeo.DSL SigabaNeo.Lattices

/-- The shape of each family records its parameter schedule and the claimed strength. -/
structure Schedule (P : Type) where
  params : ℕ → P
  strength : Growth

/-- Correctness and attribute hiding at `2^κ` for the required programs. -/
sigaba problem GrowingBranchingPE : PredicateEncryption where
  Attr := (universeAt κ).Attr
  Msg := (universeAt κ).Msg
  Required := programs κ
  Pred := programs κ
  implementation := ?
  correctness.t := growth(2 ^ κ)
  attributeHiding.t := growth(2 ^ κ)
  cost setup enc keyGen dec := ?
  assumptions
    circularRingLWE (θ : Schedule CircularRingLWE.Params) := CircularRingLWE.Game
      p := θ.params κ
      strength θ.strength
    ringLWE (θ : Schedule RingLWE.Params) := RingLWE.Game
      p := θ.params κ
      strength θ.strength

/-- The closed problem specializes the generic predicate-encryption experiment. -/
theorem primitive_eq : GrowingBranchingPE = primitive := rfl

end AdvancedEncryption.PE.BranchingProgram.Growing

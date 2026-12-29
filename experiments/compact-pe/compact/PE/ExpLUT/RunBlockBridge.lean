import PE.ExpLUT.RunBlockAlt
import PE.ExpLUT.RunBlockUnits

/-!
# The scalar units of the block convolution meet the interface of `altLower`

`logUnits_good`: `LogMul` and `WordHalf` satisfy `altUnitsGood D` for every `D`, so
`altOut_blockCols logUnits` applies at every width `S` and index `κ` (including `κ = 0`).
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Dim

/-- **The unit bridge**: `LogMul` and `WordHalf` meet the interface of `altLower`, for every `D`. -/
theorem logUnits_good (D : Dims) : altUnitsGood D logUnits := by
  refine ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun x y hx cs => ?_⟩,
    ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun x y _ cs => ?_⟩⟩
  · rw [Schoolbook.word_eq, Schoolbook.word_eq, Schoolbook.word_eq]
    exact logUnits_mul D x y hx
  · rw [Schoolbook.word_eq, Schoolbook.word_eq, Schoolbook.word_eq]
    exact logUnits_half D x y

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks

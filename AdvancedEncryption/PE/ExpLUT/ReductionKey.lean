import PE.ExpLUT.ReductionKeyHead
import PE.ExpLUT.ReductionKeySim
import PE.ExpLUT.ReductionKeyV
import PE.ExpLUT.ReductionKeyTrap
import PE.ExpLUT.ReductionKeyClear

/-!
# The reduction's key-query law

The graph decodes the predicate, evaluates it in simulation form, constructs the
auxiliary matrices and performs one box-rejection attempt. Clearing the scratch
buffers restores the representation used for the next oracle call.
-/

namespace AdvancedEncryption.ExpLUT.Red

open Arch AdvancedEncryption.PE.BranchingProgram

/-- The key channel implements the same law as the simulated experiment. -/
theorem keyLaw : KeyLaw Sw Growing.width_pos Hide.keyWI :=
  Key.keyLaw_of_parts (Key.headSpec Sw Growing.width_pos) Key.simLoopSpec Key.vLoopSpec
    Key.trapSpec Key.clearSpec

end AdvancedEncryption.ExpLUT.Red

import PE.ExpLUT.ReductionKeyHead
import PE.ExpLUT.ReductionKeySim
import PE.ExpLUT.ReductionKeyV
import PE.ExpLUT.ReductionKeyTrap
import PE.ExpLUT.ReductionKeyClear

/-!
# The reduction's key-query law

The circuit decodes the predicate, evaluates it in simulation form, constructs the
auxiliary matrices and runs the finite Gaussian preimage sampler with the simulated
trapdoor. Clearing the scratch buffers restores the representation used for the next
oracle call.
-/

namespace AdvancedCryptography.ExpLUT.Red

open Arch AdvancedCryptography.PE.BranchingProgram

/-- The key channel implements the key law of the simulated experiment. -/
theorem keyLaw : KeyLaw Sw Growing.width_pos (keyR Sw Growing.width_pos) :=
  Key.keyLaw_of_parts (Key.headSpec Sw Growing.width_pos) Key.simLoopSpec Key.vLoopSpec
    Key.trapSpec Key.clearSpec

end AdvancedCryptography.ExpLUT.Red

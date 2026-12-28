import PE.ExpLUT.RunEncRun
import PE.ExpLUT.RunEncMath

/-!
# `EncSpec`

The law of the run of `enc` (`EncRun.run_enc`, from the graph) and the same law as `encLaw`
(`EncRun.encMath`, from the scheme).
-/

namespace AdvancedEncryption.ExpLUT.Arch

open EncRun

/-- **The run of `enc`** has the law `encOutLaw`. -/
theorem EncRun.encRunLaw : EncRunLaw := fun κ mpk x μ => run_enc Sw κ AdvancedEncryption.PE.BranchingProgram.Growing.width_pos mpk x μ

/-- **`EncSpec`.** -/
theorem encSpec : EncSpec := encSpec_of encRunLaw encMath

end AdvancedEncryption.ExpLUT.Arch


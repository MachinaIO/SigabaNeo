import PE.ExpLUT.RunKeyGenAsm
import PE.ExpLUT.RunKeyGenHead
import PE.ExpLUT.RunKeyGenA
import PE.ExpLUT.RunKeyGenC1
import PE.ExpLUT.RunKeyGenC2

/-!
# `KeyGenSpec`

The perturbation sampler with the real trapdoor: the run of `keyGen` in `explutCircuit` has the
law `MP12.realLaw`. The proof puts together the parts proved in the `RunKeyGen*` modules.
-/

namespace AdvancedCryptography.ExpLUT.Arch

/-- **`KeyGenSpec`**: the run of `keyGen` has the law of the finite Gaussian key. -/
theorem keyGenSpec : KeyGenSpec :=
  keyGenSpec_of headPart partA partC1 partC2 endPart wordPart

end AdvancedCryptography.ExpLUT.Arch

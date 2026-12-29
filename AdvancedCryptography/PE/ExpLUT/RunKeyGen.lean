import PE.ExpLUT.RunKeyGenAsm
import PE.ExpLUT.RunKeyGenHead
import PE.ExpLUT.RunKeyGenA
import PE.ExpLUT.RunKeyGenC1
import PE.ExpLUT.RunKeyGenC2

/-!
# `KeyGenSpec`

One try of box rejection, with the abort key `0`: the run of `keyGen` in `explutCircuit` has the
law of `keyGenLaw`. The proof puts together the parts proved in the `RunKeyGen*` modules.
-/

namespace AdvancedCryptography.ExpLUT.Arch

/-- **`KeyGenSpec`**: the run of `keyGen` has the law of one try of box rejection. -/
theorem keyGenSpec : KeyGenSpec :=
  keyGenSpec_of headPart partA partC1 partC2 endPart wordPart

end AdvancedCryptography.ExpLUT.Arch

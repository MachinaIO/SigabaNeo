import PE.ExpLUT.RunDecSpec
import PE.ExpLUT.RunDecRounds
import PE.ExpLUT.RunDecEval
import PE.ExpLUT.RunDecTail
import PE.ExpLUT.RunDecHead

/-!
# `DecSpec`

The parts of the decryption run assembled: the rounds (`roundsSpec`), the evaluation loop
(`evalLoopSpec`), the dot product with the key and the decoding (`tailSpec`), and the parsing of
the input (`headSpec`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

/-- `DecSpec`, given the parsing of the input. -/
theorem decSpec_of_head (hH : HeadSpec) : DecSpec :=
  spec_decSpec_of hH (fun κ => evalLoopSpec Sw κ (roundsSpec Sw κ)) (fun κ => tailSpec Sw κ)

/-- **`DecSpec`**: on a well-formed input, `dec` outputs the decryption of the ciphertext. -/
theorem decSpec : DecSpec := decSpec_of_head headSpec

end AdvancedCryptography.ExpLUT.Arch

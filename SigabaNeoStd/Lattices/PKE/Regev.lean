import SigabaNeoDSL.Synthesis
import SigabaNeoStd.Lattices.PKE.Regev.DirectDec
import SigabaNeoStd.Lattices.PKE.Regev.Correct
import SigabaNeoStd.Lattices.PKE.Regev.Security
import SigabaNeoStd.Lattices.PKE.Regev.Reduction
import SigabaNeoStd.Lattices.PKE.Regev.Paper

/-! # The Regev submission

The one-bit problem `BitPKE` answered by the circuit `regev`. Correctness is `correct`; IND-CPA is
`indcpa` from the run laws of KeyGen and Enc and the efficient reduction to LWE.
-/

namespace SigabaNeo.Lattices.PKE
open SigabaNeo.DSL SigabaNeo.Oracles Regev

/-- One-bit Regev encryption as a circuit. Only IND-CPA depends on the decision premise. -/
sigaba submission Regev : BitPKE where
  PK SK CT := Bits
  implementation := regev
  controllers := fun k (a : SigabaNeo.Primitives.PublicKeyEncryption.Alg) =>
    match a with
    | .Dec => (decDriver k).controller
    | .KeyGen => SigabaNeo.Circuit.Controller.compile ⟨regev,"KeyGen",k⟩
    | .Enc => SigabaNeo.Circuit.Controller.compile ⟨regev,"Enc",k⟩
  paper := Regev.Paper.book
  oracles := [RO]
  Correct assumes nothing
  INDCPA assumes LWE (regime := Regime.regime) with growth(2 ^ (32 * κ))
  proof
    realized := by
      intro k a
      cases a with
      | Dec => exact decDriver_correct k
      | KeyGen => exact SigabaNeo.Circuit.Controller.compile_correct (prog k "KeyGen")
      | Enc => exact SigabaNeo.Circuit.Controller.compile_correct (prog k "Enc")
    Correct := correct _ rfl rfl
    INDCPA := fun h hd I hI => indcpa keyGenSpec encSpec efficient _ (fun _ _ => rfl) hd I hI

end SigabaNeo.Lattices.PKE

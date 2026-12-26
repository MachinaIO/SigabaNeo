import SigabaNeoStd.Examples.Regev.Correct
import SigabaNeoStd.Examples.Regev.Security
import SigabaNeoStd.Examples.Regev.Reduction

/-! # The Regev submission

The one-bit problem `BitPKE` answered by the graph `regev`. Correctness is `correct`; IND-CPA is
`indcpa` from the run laws of KeyGen and Enc and the efficient reduction to DLWE.
-/

namespace SigabaNeo.Examples.Regev
open SigabaNeo.DSL SigabaNeo.Foundations

/-- One-bit Regev encryption as a graph. Only IND-CPA depends on the decision premise. -/
sigaba submission Submission : BitPKE where
  PK SK CT := Bits
  implementation := regev
  oracles := [RO]
  Correct assumes nothing
  INDCPA assumes DLWE
  proof
    Correct := correct _ rfl rfl
    INDCPA := fun h hd I hI => indcpa keyGenSpec encSpec efficient _ (fun _ _ => rfl) hd I hI

end SigabaNeo.Examples.Regev

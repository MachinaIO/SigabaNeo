import SigabaNeoStd.Lattices.PKE.Regev.DirectProgram
import SigabaNeoStd.Lattices.PKE.Regev.Correct
import SigabaNeoStd.Lattices.PKE.Regev.Security
import SigabaNeoStd.Lattices.PKE.Regev.Reduction
import SigabaNeoStd.Lattices.PKE.Regev.Paper
import SigabaNeoStd.Lattices.PKE.Regev.NandCosts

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
  circuits := SigabaNeo.Circuit.Direct.Compiler.standard
  paper := Regev.Paper.book
  oracles := [RO]
  Correct assumes nothing
  INDCPA assumes LWE (regime := Regime.regime) with growth(2 ^ (32 * κ))
  proof
    realized := SigabaNeo.Circuit.Direct.Compiler.standard_correct regev Regev.supported Regev.wired
    Correct := correct _ rfl rfl
    INDCPA := fun h hd I hI => indcpa keyGenSpec encSpec efficient _ (fun _ _ => rfl) hd I hI

/-- Reusable exact cost evidence for any priority order. -/
theorem Regev.nandCosts : Regev.data.HasNandCosts Regev.gateCosts :=
  Regev.gateCosts_exact

end SigabaNeo.Lattices.PKE

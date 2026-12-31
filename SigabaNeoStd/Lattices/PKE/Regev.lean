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
  costs
    let ℓ := Size.clog2 (κ + 2)
    let d := (κ + 1) ^ 3
    let w := 20 + 6 * ℓ
    let m := (d + 1) * w + κ + 8
    let add := 5 + (19 + 6 * ℓ) * 9
    let dot := d * (w * (w * 2 + add) + add)
    let bitDot := m * (w * 2 + add)
    KeyGen := m * ((κ + 1) * add + (κ + 1) * add + 10 * w) + m * (dot + add)
    Enc := d * bitDot + (bitDot + add)
    Dec := dot + 10 * w + add
  paper := Regev.Paper.book
  oracles := [RO]
  Correct assumes nothing
  INDCPA assumes LWE (regime := Regime.regime) with growth(2 ^ (32 * κ))
  proof
    costs
      KeyGen := by regev_cost keyGen_work
      Enc := by regev_cost enc_work
      Dec := by regev_cost dec_work
    realized := SigabaNeo.Circuit.Direct.Compiler.standard_correct regev Regev.supported Regev.wired
    Correct := correct _ rfl rfl
    INDCPA := fun h hd I hI => indcpa keyGenSpec encSpec efficient _ (fun _ _ => rfl) hd I hI

end SigabaNeo.Lattices.PKE

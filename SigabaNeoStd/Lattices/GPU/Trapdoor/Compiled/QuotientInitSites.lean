import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientInit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShiftSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientNormalizeSites

/-!
# Quotient initialization in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Init
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 404 to 412 and 563 to 572 of `white_kernel`. -/
theorem white_code : Code Shift.white white_kernel.body := ⟨by decide,rfl,rfl⟩

/-- The positions, the cleared register, the address of the quotient, the
wide source and the registers of the denominator and its extension. The
clearing block ends where the normalisation starts. -/
theorem white_registers :
    clear Shift.white = 404 ∧ cleared Shift.white = Normalize.white.pc ∧
    enter Shift.white = 563 ∧ zero Shift.white = 421 ∧ quot Shift.white = 348 ∧
    wide Shift.white = 402 ∧
    (List.range 8).map (den Shift.white) = (List.range 8).map Normalize.white.out ∧
    (List.range 8).map (ext Shift.white) = [561,562,563,564,565,566,567,568] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Init

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientInit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShiftSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientNormalizeSites

/-!
# The quotient initialisations in white and gadget

Each certificate compares the nine decoded instructions of the clearing
block and the ten of the entry block with the shared programs. The sites
are those of the remainder shift, which starts where the entry block ends.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Init
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 404 to 412 and 563 to 572 of `white_kernel`. -/
theorem white_code : Code Shift.white white_kernel.body := ⟨by decide,rfl,rfl⟩

/-- PCs 668 to 676 and 827 to 836 of `gadget_kernel`. -/
theorem gadgetA_code : Code Shift.gadgetA gadget_kernel.body := ⟨by decide,rfl,rfl⟩

/-- PCs 3131 to 3139 and 3290 to 3299 of `gadget_kernel`. -/
theorem gadgetB_code : Code Shift.gadgetB gadget_kernel.body := ⟨by decide,rfl,rfl⟩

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

theorem gadgetA_registers :
    clear Shift.gadgetA = 668 ∧ cleared Shift.gadgetA = Normalize.gadgetA.pc ∧
    enter Shift.gadgetA = 827 ∧ zero Shift.gadgetA = 642 ∧ quot Shift.gadgetA = 569 ∧
    wide Shift.gadgetA = 623 ∧
    (List.range 8).map (den Shift.gadgetA) = (List.range 8).map Normalize.gadgetA.out ∧
    (List.range 8).map (ext Shift.gadgetA) = [782,783,784,785,786,787,788,789] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetB_registers :
    clear Shift.gadgetB = 3131 ∧ cleared Shift.gadgetB = Normalize.gadgetB.pc ∧
    enter Shift.gadgetB = 3290 ∧ zero Shift.gadgetB = 2852 ∧ quot Shift.gadgetB = 2779 ∧
    wide Shift.gadgetB = 2833 ∧
    (List.range 8).map (den Shift.gadgetB) = (List.range 8).map Normalize.gadgetB.out ∧
    (List.range 8).map (ext Shift.gadgetB) = [2992,2993,2994,2995,2996,2997,2998,2999] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Init

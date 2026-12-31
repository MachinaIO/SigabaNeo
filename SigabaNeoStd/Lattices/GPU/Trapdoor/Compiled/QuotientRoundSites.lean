import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientRound
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShiftSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientSubSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientBitSites

/-!
# The three compiled quotient loop iterations in white and gadget

White runs instructions 573 to 681, gadget 837 to 945 and 3300 to 3408. Each
certificate joins the certificates of the four blocks of a site: the remainder
shift, the comparison, the subtraction and the quotient bit update.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Round
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 573 to 681 of `white_kernel`, leaving the loop at 682. -/
theorem white_code : Code Shift.white white_kernel.body :=
  ⟨Shift.white_code,Lex.whiteDivide_code,
    subCode Sub.white_code rfl rfl rfl rfl (by decide),Bit.white_code⟩

/-- PCs 837 to 945 of `gadget_kernel`, leaving the loop at 946. -/
theorem gadgetA_code : Code Shift.gadgetA gadget_kernel.body :=
  ⟨Shift.gadgetA_code,Lex.gadgetDivideA_code,
    subCode Sub.gadgetA_code rfl rfl rfl rfl (by decide),Bit.gadgetA_code⟩

/-- PCs 3300 to 3408 of `gadget_kernel`, leaving the loop at 3409. -/
theorem gadgetB_code : Code Shift.gadgetB gadget_kernel.body :=
  ⟨Shift.gadgetB_code,Lex.gadgetDivideB_code,
    subCode Sub.gadgetB_code rfl rfl rfl rfl (by decide),Bit.gadgetB_code⟩

/-- The exit, the three array addresses, the bit index and the denominator registers. -/
theorem white_registers : exit Shift.white = 682 ∧
    [Shift.white.ptr,Shift.white.ptr+1,Shift.white.ptr+2] = [346,347,348] ∧
    Shift.white.count = 569 ∧
    (List.range 8).map (den Shift.white) = [561,562,563,564,565,566,567,568] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem gadgetA_registers : exit Shift.gadgetA = 946 ∧
    [Shift.gadgetA.ptr,Shift.gadgetA.ptr+1,Shift.gadgetA.ptr+2] = [567,568,569] ∧
    Shift.gadgetA.count = 790 ∧
    (List.range 8).map (den Shift.gadgetA) = [782,783,784,785,786,787,788,789] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem gadgetB_registers : exit Shift.gadgetB = 3409 ∧
    [Shift.gadgetB.ptr,Shift.gadgetB.ptr+1,Shift.gadgetB.ptr+2] = [2777,2778,2779] ∧
    Shift.gadgetB.count = 3000 ∧
    (List.range 8).map (den Shift.gadgetB) = [2992,2993,2994,2995,2996,2997,2998,2999] :=
  ⟨rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Round

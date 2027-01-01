import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientRound
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShiftSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientSubSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientBitSites

/-!
# Quotient loop in the white sampler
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

/-- The exit, the three array addresses, the bit index and the denominator registers. -/
theorem white_registers : exit Shift.white = 682 ∧
    [Shift.white.ptr,Shift.white.ptr+1,Shift.white.ptr+2] = [346,347,348] ∧
    Shift.white.count = 569 ∧
    (List.range 8).map (den Shift.white) = [561,562,563,564,565,566,567,568] :=
  ⟨rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Round

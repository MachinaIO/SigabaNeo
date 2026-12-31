import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-!
# The three compiled remainder shifts in white and gadget

Each certificate compares all thirty-one decoded instructions of a site with
the shared program. The block ends at the comparison gate that follows it.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Shift
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 573 to 603 of `white_kernel`, ending at the gate at 604. -/
def white : Site := ⟨573,346⟩

theorem white_code : Code white white_kernel.body := rfl

/-- PCs 837 to 867 of `gadget_kernel`, ending at the gate at 868. -/
def gadgetA : Site := ⟨837,567⟩

theorem gadgetA_code : Code gadgetA gadget_kernel.body := rfl

/-- PCs 3300 to 3330 of `gadget_kernel`, ending at the gate at 3331. -/
def gadgetB : Site := ⟨3300,2777⟩

theorem gadgetB_code : Code gadgetB gadget_kernel.body := rfl

/-- The word registers, the counter, its copy, the range of temporaries and the final PC. -/
theorem white_registers : (List.range 8).map white.word = [353,368,386,560,408,413,418,420] ∧
    white.count = 569 ∧ white.copy = 570 ∧ white.ptr+238 = 584 ∧ white.stop = 604 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetA_registers :
    (List.range 8).map gadgetA.word = [574,589,607,781,629,634,639,641] ∧
    gadgetA.count = 790 ∧ gadgetA.copy = 791 ∧ gadgetA.ptr+238 = 805 ∧ gadgetA.stop = 868 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetB_registers :
    (List.range 8).map gadgetB.word = [2784,2799,2817,2991,2839,2844,2849,2851] ∧
    gadgetB.count = 3000 ∧ gadgetB.copy = 3001 ∧ gadgetB.ptr+238 = 3015 ∧ gadgetB.stop = 3331 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Shift

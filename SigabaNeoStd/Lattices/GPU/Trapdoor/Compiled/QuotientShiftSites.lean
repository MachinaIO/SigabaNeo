import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs

/-!
# Remainder shift in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Shift
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 573 to 603 of `white_kernel`, ending at the gate at 604. -/
def white : Site := ⟨573,346⟩

theorem white_code : Code white white_kernel.body := rfl

/-- The word registers, the counter, its copy, the range of temporaries and the final PC. -/
theorem white_registers : (List.range 8).map white.word = [353,368,386,560,408,413,418,420] ∧
    white.count = 569 ∧ white.copy = 570 ∧ white.ptr+238 = 584 ∧ white.stop = 604 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Shift

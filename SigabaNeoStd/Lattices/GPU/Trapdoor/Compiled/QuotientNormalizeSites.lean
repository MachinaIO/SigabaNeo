import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientNormalize
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-!
# The three compiled denominator normalisations in white and gadget

Each certificate compares all 136 decoded instructions of a site with the
shared program. The block ends at the comparison gate that follows it.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Normalize
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 413 to 548 of `white_kernel`, ending at the gate at 549. -/
def white : Site := ⟨413,346,by decide⟩

theorem white_code : Code white white_kernel.body := rfl

/-- PCs 677 to 812 of `gadget_kernel`, ending at the gate at 813. -/
def gadgetA : Site := ⟨677,567,by decide⟩

theorem gadgetA_code : Code gadgetA gadget_kernel.body := rfl

/-- PCs 3140 to 3275 of `gadget_kernel`, ending at the gate at 3276. -/
def gadgetB : Site := ⟨3140,2777,by decide⟩

theorem gadgetB_code : Code gadgetB gadget_kernel.body := rfl

/-- The input registers, the output registers, the address register, the
range of written registers and the final PC. -/
theorem white_registers :
    (List.range 8).map white.word = [271,288,308,327,333,339,344,345] ∧
    (List.range 8).map white.out = [549,548,545,542,539,536,533,530] ∧
    white.slot = 347 ∧ white.cut = 422 ∧ white.last = 549 ∧ white.stop = 549 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetA_registers :
    (List.range 8).map gadgetA.word = [492,509,529,548,554,560,565,566] ∧
    (List.range 8).map gadgetA.out = [770,769,766,763,760,757,754,751] ∧
    gadgetA.slot = 568 ∧ gadgetA.cut = 643 ∧ gadgetA.last = 770 ∧ gadgetA.stop = 813 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetB_registers :
    (List.range 8).map gadgetB.word = [2702,2719,2739,2758,2764,2770,2775,2776] ∧
    (List.range 8).map gadgetB.out = [2980,2979,2976,2973,2970,2967,2964,2961] ∧
    gadgetB.slot = 2778 ∧ gadgetB.cut = 2853 ∧ gadgetB.last = 2980 ∧ gadgetB.stop = 3276 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Normalize

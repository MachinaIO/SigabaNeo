import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarArithmetic
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientInitSites

/-!
# The scalar product and square in white and gadget

Each certificate compares the 153 decoded instructions of a site with the
shared listing of `ScalarArithmetic.lean`. The sites lead into those of
the normalisation and of the remainder shift, and the block ends at the
first store of the numerator.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arithmetic
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 243 to 395 of `white_kernel`. -/
def white : Site := ⟨243,253⟩

theorem white_code : Code white white_kernel.body := rfl

/-- PCs 507 to 659 of `gadget_kernel`. -/
def gadgetA : Site := ⟨507,474⟩

theorem gadgetA_code : Code gadgetA gadget_kernel.body := rfl

/-- PCs 2970 to 3122 of `gadget_kernel`. -/
def gadgetB : Site := ⟨2970,2684⟩

theorem gadgetB_code : Code gadgetB gadget_kernel.body := rfl

/-- The following sites, the exit, the three registers of the numerator
and of each factor, the wide register and the registers of the product,
the square and the pointers. -/
theorem white_registers :
    white.normalize = Quotient.Normalize.white ∧ white.shift = Quotient.Shift.white ∧
    white.stop = 396 ∧
    [white.numLow,white.numHigh,white.numTop] = [254,255,258] ∧
    [white.leftLow,white.leftHigh,white.leftTop] = [261,262,263] ∧
    [white.rightLow,white.rightHigh,white.rightTop] = [265,266,267] ∧
    white.wide = 402 ∧
    (List.range 8).map white.den = [271,288,308,327,333,339,344,345] ∧
    (List.range 8).map white.num = [353,368,386,403,408,413,418,420] ∧
    (List.range 5).map white.ptr = [346,347,348,349,350] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetA_registers :
    gadgetA.normalize = Quotient.Normalize.gadgetA ∧ gadgetA.shift = Quotient.Shift.gadgetA ∧
    gadgetA.stop = 660 ∧
    [gadgetA.numLow,gadgetA.numHigh,gadgetA.numTop] = [475,476,479] ∧
    [gadgetA.leftLow,gadgetA.leftHigh,gadgetA.leftTop] = [482,483,484] ∧
    [gadgetA.rightLow,gadgetA.rightHigh,gadgetA.rightTop] = [486,487,488] ∧
    gadgetA.wide = 623 ∧
    (List.range 8).map gadgetA.den = [492,509,529,548,554,560,565,566] ∧
    (List.range 8).map gadgetA.num = [574,589,607,624,629,634,639,641] ∧
    (List.range 5).map gadgetA.ptr = [567,568,569,570,571] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetB_registers :
    gadgetB.normalize = Quotient.Normalize.gadgetB ∧ gadgetB.shift = Quotient.Shift.gadgetB ∧
    gadgetB.stop = 3123 ∧
    [gadgetB.numLow,gadgetB.numHigh,gadgetB.numTop] = [2685,2686,2689] ∧
    [gadgetB.leftLow,gadgetB.leftHigh,gadgetB.leftTop] = [2692,2693,2694] ∧
    [gadgetB.rightLow,gadgetB.rightHigh,gadgetB.rightTop] = [2696,2697,2698] ∧
    gadgetB.wide = 2833 ∧
    (List.range 8).map gadgetB.den = [2702,2719,2739,2758,2764,2770,2775,2776] ∧
    (List.range 8).map gadgetB.num = [2784,2799,2817,2834,2839,2844,2849,2851] ∧
    (List.range 5).map gadgetB.ptr = [2777,2778,2779,2780,2781] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arithmetic

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarArithmetic
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientInitSites

/-!
# Scalar product and square in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arithmetic
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 243 to 395 of `white_kernel`. -/
def white : Site := ⟨243,253⟩

theorem white_code : Code white white_kernel.body := rfl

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

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arithmetic

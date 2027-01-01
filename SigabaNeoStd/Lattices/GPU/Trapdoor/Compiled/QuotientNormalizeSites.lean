import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientNormalize
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs

/-!
# Denominator normalization in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Normalize
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 413 to 548 of `white_kernel`, ending at the gate at 549. -/
def white : Site := ⟨413,346,by decide⟩

theorem white_code : Code white white_kernel.body := rfl

/-- The input registers, the output registers, the address register, the
range of written registers and the final PC. -/
theorem white_registers :
    (List.range 8).map white.word = [271,288,308,327,333,339,344,345] ∧
    (List.range 8).map white.out = [549,548,545,542,539,536,533,530] ∧
    white.slot = 347 ∧ white.cut = 422 ∧ white.last = 549 ∧ white.stop = 549 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Normalize

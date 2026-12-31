import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate

/-!
# Displacements and row stride in the compiled dot-product reduction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout

private def specialize (base w : ℕ) : PInstr → PInstr
  | (g,.ld .weak (.sp .global) 8 ds (.disp r 64 1372160)) =>
    (g,.ld .weak (.sp .global) 8 ds (.disp r 64 (.ofNat (16*imageIndex w))))
  | (g,.alu (.mulWide 32 false) d [.reg r,.imm 1984]) =>
    (g,.alu (.mulWide 32 false) d [.reg r,.imm (64*w)])
  | (g,.st .weak (.sp .global) 8 (.disp r 64 5586944) ss) =>
    (g,.st .weak (.sp .global) 8 (.disp r 64 (.ofNat (16*pitch base w))) ss)
  | (g,.st .weak (.sp .global) 8 (.disp r 64 5586952) ss) =>
    (g,.st .weak (.sp .global) 8 (.disp r 64 (.ofNat (16*pitch base w+8))) ss)
  | i => i

def kernel (base w : ℕ) : KDecoded :=
  { dot_kernel with body := dot_kernel.body.map (specialize base w) }

theorem binary : kernel 2 31 = dot_kernel := by rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot

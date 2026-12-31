import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNormV
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout

/-!
# Physical layout of the single-component norm reduction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout

private def specialize (base w : ℕ) : PInstr → PInstr
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 2793472)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (.ofNat (4*(2*pitch base w)))))
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 4190208)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (.ofNat (4*(3*pitch base w)))))
  | (g,.st .weak (.sp .global) 8 (.disp r 64 1372160) ss) =>
    (g,.st .weak (.sp .global) 8 (.disp r 64 (.ofNat (16*imageIndex w))) ss)
  | (g,.st .weak (.sp .global) 8 (.disp r 64 5586944) ss) =>
    (g,.st .weak (.sp .global) 8 (.disp r 64 (.ofNat (16*pitch base w))) ss)
  | (g,.st .weak (.sp .global) 8 (.disp r 64 5586952) ss) =>
    (g,.st .weak (.sp .global) 8 (.disp r 64 (.ofNat (16*pitch base w+8))) ss)
  | i => i

def kernel (base w : ℕ) : KDecoded :=
  { norm_v_kernel with body := norm_v_kernel.body.map (specialize base w) }

theorem binary : kernel 2 31 = norm_v_kernel := by rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

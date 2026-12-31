import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeAdvance
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate

/-!
# Displacements of the two residue pairs in advance_kernel

Each plane is addressed from the same lane-local byte offset. The first
loads add the offset of the product once and reuse it across both limbs.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout

private def specialize (base w : ℕ) : PInstr → PInstr
  | (g,.alu (.add 64) d [.reg r,.imm 2793472]) =>
    (g,.alu (.add 64) d [.reg r,.imm (4*(2*pitch base w))])
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 1396736)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (.ofNat (4*pitch base w))))
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 2793472)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (.ofNat (4*(2*pitch base w)))))
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 4190208)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (.ofNat (4*(3*pitch base w)))))
  | (g,.st .weak (.sp .global) 4 (.disp r 64 1396736) ss) =>
    (g,.st .weak (.sp .global) 4 (.disp r 64 (.ofNat (4*pitch base w))) ss)
  | i => i

def kernel (base w : ℕ) : KDecoded :=
  { advance_kernel with body := advance_kernel.body.map (specialize base w) }

theorem binary : kernel 2 31 = advance_kernel := by rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance

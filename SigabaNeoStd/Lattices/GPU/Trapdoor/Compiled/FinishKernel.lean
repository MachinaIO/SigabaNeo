import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeFinish
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FinishSplitDecode
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout

/-!
# Displacements of finish_kernel in each supported profile

The compiler emits one of two bodies, selected by the number of residues
that hold a correction. Width changes the offset of the status word, and
the workspace stride changes the offset of the second residue.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout Recovery

private def single (w : ℕ) : PInstr → PInstr
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 1368064)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (.ofNat (4*ap w))))
  | i => i

private def double (base w : ℕ) : PInstr → PInstr
  | (g,.ld .weak (.sp .global) 4 ds (.disp 10 64 1146880)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp 10 64 (.ofNat (4*ap w))))
  | (g,.ld .weak (.sp .global) 4 ds (.disp 20 64 1146880)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp 20 64 (.ofNat (4*pitch base w))))
  | i => i

/-- The body compiled when one residue holds the correction, or two. -/
def variant : Bool → ℕ → ℕ → KDecoded
  | false, _, w => { finish_kernel with body := finish_kernel.body.map (single w) }
  | true, base, w =>
    { finish_split_kernel with body := finish_split_kernel.body.map (double base w) }

/-- Whether `corrections` in `mp12.cuh` selects the two-prime recovery. -/
def split (base w : ℕ) : Bool := decide (corrections base w ≠ 1)

def kernel (base w : ℕ) : KDecoded := variant (split base w) base w

theorem binary : kernel 2 31 = finish_kernel := by rfl

theorem byteProfile : kernel 256 4 = finish_split_kernel := by rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNorm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.KeyLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate

/-!
# Specializing the row-norm entry from mp12.cu

The block always has 256 lanes. Each lane visits four coefficients per
digit. The compiler uses a shift when the row length is a power of two.
All offsets below include the headers and the two secret planes of Key.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout

/-- The row-bound field is indexed in 64-bit words. -/
abbrev rowIndex (w : ℕ) := (flagIndex w - 2)/2

/-- The first value that makes norm_kernel mark a key invalid. -/
abbrev threshold (w : ℕ) := 2 + 2*2*1024*1024*136*w

theorem sizes (w : ℕ) :
    gramHi w + w*w*1024 = 2*rowIndex w ∧ flagIndex w = 2*rowIndex w+2 ∧
    threshold w = 2+570425344*w := by
  unfold rowIndex flagIndex gramHi gramLo secretHi secretLo shortCount threshold
  exact ⟨by omega,by omega,rfl⟩

def scale (w : ℕ) : PInstr :=
  if 2^(w*1024).log2 = w*1024 then
    (none,.alu (.shl 32) 10 [.reg 9,.imm (w*1024).log2])
  else (none,.alu (.mulLo 32) 10 [.reg 9,.imm (w*1024)])

private def specialize (w : ℕ) : PInstr → PInstr
  | (none,.alu (.mulLo 32) 10 [.reg 9,.imm 31744]) => scale w
  | (g,.alu op d [.reg a,.imm k]) =>
    (g,.alu op d [.reg a,.imm
      (if k = 31743 then w*1024-1 else if k = 31744 then w*1024
       else if k = 43159616 then 8*rowIndex w else if k = 43159624 then 4*flagIndex w
       else if k = 17683185666 then threshold w else k)])
  | (g,.ld .weak (.sp .global) 4 ds (.disp 15 64 39223360)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp 15 64 (.ofNat (4*gramHi w))))
  | (g,.st .weak (.sp .global) 4 (.disp 15 64 39223360) ss) =>
    (g,.st .weak (.sp .global) 4 (.disp 15 64 (.ofNat (4*gramHi w))) ss)
  | i => i

def kernel (w : ℕ) : KDecoded :=
  { norm_kernel with body := norm_kernel.body.map (specialize w) }

theorem binary : kernel 31 = norm_kernel := by rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.LiftSplitDecode
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout

/-!
# The lift entry of every supported profile and its launch

`nvcc` emits one of two instruction sequences for `lift_kernel`. A profile
whose proposal bound is below the auxiliary prime keeps each coordinate
whole, and only the distance to the second residue array depends on the
profile. Every other profile splits a coordinate at `scale` bits. The mask
of the low part, the shift of the high part and the same distance are then
the only immediates that change.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout

private def keep (base w : ℕ) : PInstr → PInstr
  | (g,.st .weak (.sp .global) 4 (.disp r 64 1396736) ss) =>
    (g,.st .weak (.sp .global) 4 (.disp r 64 (.ofNat (4*pitch base w))) ss)
  | i => i

private def divide (base w : ℕ) : PInstr → PInstr
  | (g,.alu (.and 32) d [.reg r,.imm 127]) =>
    (g,.alu (.and 32) d [.reg r,.imm (2^Decision.shift base-1)])
  | (g,.alu (.shr 64 false) d [.reg r,.imm 7]) =>
    (g,.alu (.shr 64 false) d [.reg r,.imm (Decision.shift base)])
  | (g,.st .weak (.sp .global) 4 (.disp r 64 1146880) ss) =>
    (g,.st .weak (.sp .global) 4 (.disp r 64 (.ofNat (4*pitch base w))) ss)
  | i => i

/-- The entry of a profile that stores each coordinate whole. -/
def single (base w : ℕ) : KDecoded :=
  { lift_kernel with body := lift_kernel.body.map (keep base w) }

/-- The entry of a profile that stores a low and a high part. -/
def double (base w : ℕ) : KDecoded :=
  { lift_split_kernel with body := lift_split_kernel.body.map (divide base w) }

def kernel (base w : ℕ) : KDecoded :=
  if Lifting.components base = 1 then single base w else double base w

theorem kernel_single {base : ℕ} (w : ℕ) (h : Lifting.components base = 1) :
    kernel base w = single base w := ite_eq_left h

theorem kernel_double {base : ℕ} (w : ℕ) (h : ¬Lifting.components base = 1) :
    kernel base w = double base w := ite_eq_right h

theorem single_binary : single 2 31 = lift_kernel := by rfl

theorem double_bytes : double 256 4 = lift_split_kernel := by rfl

/-- The binary profile is the certified decoding of `Reference/lift.ptx`. -/
theorem binary : kernel 2 31 = lift_kernel :=
  (kernel_single 31 (by decide)).trans single_binary

/-- The byte profile is the certified decoding of `Reference/lift_split.ptx`. -/
theorem bytes : kernel 256 4 = lift_split_kernel :=
  (kernel_double 4 (by decide)).trans double_bytes

theorem binary_decoded : decodeEntry liftArt = some (kernel 2 31) :=
  binary ▸ lift_ptx_decoded

theorem bytes_decoded : decodeEntry lift_splitArt = some (kernel 256 4) :=
  bytes ▸ lift_split_ptx_decoded

namespace Grid

/-- One lane per proposal coefficient in blocks of 256. -/
abbrev Id (w : ℕ) := Threads (4*(136+w)) 1

/-- Number of 64-bit proposal words. -/
abbrev words (w : ℕ) := (136+w)*1024

def launch (w : ℕ) (src dst : Buffer) (heap : List Alloc) :=
  grid (4*(136+w)) 1 [src.addr,dst.addr] heap

abbrev machine (base w : ℕ) (src dst : Buffer) (heap : List Alloc) :=
  (launch w src dst heap).prog (kernel base w)

/-- The proposal and the two residue arrays at the start of the workspace.
The second array begins one workspace stride after the first. -/
structure Placement (base w : ℕ) (src dst : Buffer) (heap : List Alloc) : Prop where
  width : w ≤ 60
  admit : (launch w src dst heap).Admits (kernel base w)
  source : src.Fits heap (8*words w)
  target : dst.Fits heap (4*(pitch base w+Lifting.components base*words w))
  apart : src.slot ≠ dst.slot

structure Input (base w : ℕ) (src dst : Buffer) (heap : List Alloc) (p : ℕ → ℤ) : Prop
    extends Placement base w src dst heap where
  data : ∀ i < words w, src.initialized (machine base w src dst heap).init 8 i
    ((p i % 2^64).toNat)

theorem words_eq (w : ℕ) : words w = (136+w)*1024 := rfl

theorem index_lt {w : ℕ} (t : Id w) : index t < words w := by
  have := index_bound (by omega : 0 < 4*(136+w)) t
  change index t < (136+w)*1024
  omega

end Grid

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift

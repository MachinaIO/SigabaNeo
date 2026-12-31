import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeInitDigits
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.InitVariants
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Interval

/-!
# Register schedules of init_digits_kernel at each window boundary

The shifts are specializations of the same 128-bit extraction. Width
changes only the image offset and the stride to the second residue.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout

private def template (s : ℕ) : KDecoded :=
  if s = 0 then init_digits_kernel
  else if s < 8 then init_digits_s1_kernel
  else if s = 8 then init_digits_s8_kernel
  else if s = 9 then init_digits_s9_kernel
  else if s < 16 then init_digits_s10_kernel
  else if s = 16 then init_digits_s16_kernel
  else if s < 24 then init_digits_s17_kernel
  else if s = 24 then init_digits_s24_kernel
  else init_digits_s25_kernel

/-- A shifted, masked input starts in plane eight or seven. -/
private def padding (s : ℕ) := if s < 16 then 16-s else 40-s

private def immediate (s : ℕ) (op : AluOp) (d k : ℕ) : ℕ :=
  match op, d with
  | .shl 32, 41 | .shl 32, 44 => padding s
  | .and 32, 42 | .and 32, 45 => (2^(24-padding s)-1) <<< padding s
  | .shr 64 false, 46 | .shr 32 false, 46 => s-16
  | .shr 64 false, 49 | .shr 64 false, 51 | .shr 64 false, 52 => 8+s
  | .shr 64 false, 55 | .shr 64 false, 57 | .shr 64 false, 58 => 32+s
  | .shl 32, _ => 32-s
  | .shr 32 false, 61 | .shr 32 false, 63 | .shr 32 false, 64 => s-9
  | _, _ => k

private def specialize (s base w : ℕ) : PInstr → PInstr
  | (g,.alu op d [.reg r,.imm k]) => (g,.alu op d [.reg r,.imm (immediate s op d k)])
  | (g,.ld .weak (.sp .global) 8 ds (.disp r 64 1372160)) =>
    (g,.ld .weak (.sp .global) 8 ds (.disp r 64 (.ofNat (16*imageIndex w))))
  | (g,.st .weak (.sp .global) 4 (.disp r 64 1396736) ss) =>
    (g,.st .weak (.sp .global) 4 (.disp r 64 (.ofNat (4*pitch base w))) ss)
  | i => i

def program (s base w : ℕ) : KDecoded :=
  { init_digits_kernel with body :=
      (init_digits_kernel.body.take 13).map (specialize 0 base w) ++
      ((template s).body.drop 13).map (specialize s base w) }

abbrev kernel (base w : ℕ) := program (Decision.shift base) base w

theorem binary : kernel 2 31 = init_digits_kernel := by rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init

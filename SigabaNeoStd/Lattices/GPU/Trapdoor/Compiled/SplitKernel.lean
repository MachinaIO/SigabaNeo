import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNormVSplit6
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNormVSplit8
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNormVSplit16
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate

/-!
# Instruction schedules of norm_v with two components
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout

/-- nvcc reuses the literal register as a shuffle distance for these two shifts. -/
inductive Form where
  | regular
  | eight
  | sixteen

def form (base : ℕ) : Form :=
  if Decision.shift base = 8 then .eight else if Decision.shift base = 16 then .sixteen else .regular

private def template : Form → KDecoded
  | .regular => norm_v_split6_kernel
  | .eight => norm_v_split8_kernel
  | .sixteen => norm_v_split16_kernel

private def specialize (base w : ℕ) : PInstr → PInstr
  | (g,.alu (.add 64) 15 [.reg 13,.imm _]) =>
    (g,.alu (.add 64) 15 [.reg 13,.imm (4*(2*pitch base w))])
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 1396736)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (.ofNat (4*pitch base w))))
  | (g,.alu (.shr 64 false) 58 [.reg 56,.imm _]) =>
    (g,.alu (.shr 64 false) 58 [.reg 56,.imm (64-Decision.shift base)])
  | (g,.alu (.shl 64) 59 [.reg 57,.imm _]) =>
    (g,.alu (.shl 64) 59 [.reg 57,.imm (Decision.shift base)])
  | (g,.alu (.shl 64) 61 [.reg 56,.imm _]) =>
    (g,.alu (.shl 64) 61 [.reg 56,.imm (Decision.shift base)])
  | (g,.st .weak (.sp .global) 8 (.disp r 64 1372160) ss) =>
    (g,.st .weak (.sp .global) 8 (.disp r 64 (.ofNat (16*imageIndex w))) ss)
  | (g,.alu (.add 64) 283 [.reg 282,.imm _]) =>
    (g,.alu (.add 64) 283 [.reg 282,.imm (16*pitch base w)])
  | (g,.st .weak (.sp .global) 8 (.disp 283 64 1984) ss) =>
    (g,.st .weak (.sp .global) 8 (.disp 283 64 (.ofNat (64*w))) ss)
  | (g,.st .weak (.sp .global) 8 (.disp 283 64 1992) ss) =>
    (g,.st .weak (.sp .global) 8 (.disp 283 64 (.ofNat (64*w+8))) ss)
  | (g,.st .weak (.sp .global) 8 (.disp 283 64 3968) ss) =>
    (g,.st .weak (.sp .global) 8 (.disp 283 64 (.ofNat (128*w))) ss)
  | (g,.st .weak (.sp .global) 8 (.disp 283 64 3976) ss) =>
    (g,.st .weak (.sp .global) 8 (.disp 283 64 (.ofNat (128*w+8))) ss)
  | i => i

def program (f : Form) (base w : ℕ) : KDecoded :=
  { norm_v_split6_kernel with body :=
      (norm_v_split6_kernel.body.take 59 ++ (template f).body.drop 59).map (specialize base w) }

abbrev kernel (base w : ℕ) := program (form base) base w

theorem six : kernel 65 31 = norm_v_split6_kernel := by rfl
theorem eight : kernel 257 31 = norm_v_split8_kernel := by rfl
theorem sixteen : kernel 65537 31 = norm_v_split16_kernel := by rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split

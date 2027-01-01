import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Scripts
import SigabaNeoStd.Lattices.GPU.Trapdoor.Recovery

/-!
# One compiled gadget sampler for the supported profiles

The template contains a single call site for extra, lift and positional
draws. The profile fixes the offsets, bucket sizes, bounds and weights.
Its registers, branches and memory operations stay the same.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open WorkLayout Geometric

/-- Highest positional digit of the minimal prefix. -/
abbrev last (base : ℕ) := Nat.clog base 2013265921 - 1

/-- The success guard for a digit and the final remainder. -/
abbrev limit (base : ℕ) := 64*2^gLog base

private def specialize (base w : ℕ) : PInstr → PInstr
  | (g,.alu (.add 64) d [.reg r,.imm 1880064]) =>
    (g,.alu (.add 64) d [.reg r,.imm (4*drawStatus w)])
  | (g,.alu (.add 64) 42 [.reg 41,.imm 1368064]) =>
    (g,.alu (.add 64) 42 [.reg 41,.imm (4*ap w)])
  | (g,.alu (.add 64) 93 [.reg 92,.imm 2793472]) =>
    (g,.alu (.add 64) 93 [.reg 92,.imm (8*pitch base w)])
  | (g,.st .weak (.sp .global) 4 (.disp r 64 2793472) ss) =>
    (g,.st .weak (.sp .global) 4 (.disp r 64 (.ofNat (8*pitch base w))) ss)
  | (g,.st .weak (.sp .global) 4 (.disp r 64 1396736) ss) =>
    (g,.st .weak (.sp .global) 4 (.disp r 64 (.ofNat (4*pitch base w))) ss)
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 1368064)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (.ofNat (4*ap w))))
  | (g,.alu .mov 32 [.imm _]) => (g,.alu .mov 32 [.imm w])
  | (g,.alu .mov 94 [.imm _]) => (g,.alu .mov 94 [.imm (Recovery.corrections base w)])
  | (g,.alu .mov 117 [.imm _]) => (g,.alu .mov 117 [.imm (w-Nat.clog base 2013265921)])
  | (g,.alu .mov 118 [.imm _]) => (g,.alu .mov 118 [.imm w])
  | (g,.alu .mov 119 [.imm _]) => (g,.alu .mov 119 [.imm base])
  | (g,.alu .mov 120 [.imm _]) => (g,.alu .mov 120 [.imm (base^last base*base%2013265921)])
  | (g,.alu .mov 121 [.imm _]) => (g,.alu .mov 121 [.imm (base^last base)])
  | (g,.alu .mov 122 [.imm _]) => (g,.alu .mov 122 [.imm (gadgetHalf base)])
  | (g,.alu .mov 123 [.imm _]) => (g,.alu .mov 123 [.imm (liftHalf base (last base))])
  | (g,.alu .mov 124 [.imm _]) => (g,.alu .mov 124 [.imm (digitHalf base)])
  | (g,.alu .mov 125 [.imm _]) => (g,.alu .mov 125 [.imm (normAt base (last base))])
  | (g,.alu .mov 466 [.imm _]) => (g,.alu .mov 466 [.imm (2^gLog base)])
  | (g,.alu (.setp .gt 32 false) d [.reg r,.imm 896]) =>
    (g,.alu (.setp .gt 32 false) d [.reg r,.imm (columnWords base w)])
  | (g,.alu (.setp .lt 32 false) 2346 [.reg 2345,.imm _]) =>
    (g,.alu (.setp .lt 32 false) 2346 [.reg 2345,.imm (columnWords base w+1)])
  | (g,.alu (.flt .mul f n .rn x y) d [.reg r,.imm 4589168020290535424]) =>
    (g,.alu (.flt .mul f n .rn x y) d [.reg r,.imm (Double.PTX.inverseBits (gLog base))])
  | (g,.alu (.add 64) 2347 [.reg 236,.imm _]) =>
    (g,.alu (.add 64) 2347 [.reg 236,.imm (limit base)])
  | (g,.alu (.setp .lt 64 false) 2348 [.reg 2347,.imm _]) =>
    (g,.alu (.setp .lt 64 false) 2348 [.reg 2347,.imm (2*limit base+1)])
  | (g,.alu (.cvt 128 64 false) 2419 [.imm _]) =>
    (g,.alu (.cvt 128 64 false) 2419 [.imm (limit base)])
  | (g,.alu (.setp .gt 64 false) 2428 [.reg 2417,.imm _]) =>
    (g,.alu (.setp .gt 64 false) 2428 [.reg 2417,.imm (2*limit base)])
  | i => i

def kernel (base w : ℕ) : KDecoded :=
  { gadget_kernel with body := gadget_kernel.body.map (specialize base w) }

set_option maxRecDepth 500000 in
theorem binary : kernel 2 31 = gadget_kernel := by rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

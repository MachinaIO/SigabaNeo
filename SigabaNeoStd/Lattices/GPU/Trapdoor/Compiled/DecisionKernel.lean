import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionFirst
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.KeyLayout

/-!
# One first-decision instruction sequence for every radix and width
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout

/-- The square of a one- or two-component image has one or three planes. -/
def count (base : ℕ) := 2*Lifting.components base - 1

theorem count_cases (base : ℕ) : count base = 1 ∨ count base = 3 := by
  unfold count Lifting.components
  split <;> decide

private def specialize (scale base w : ℕ) : PInstr → PInstr
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 43159624)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (.ofNat (4*KeyLayout.flagIndex w))))
  | (g,.alu (.add 64) d [.reg r,.imm 43159624]) =>
    (g,.alu (.add 64) d [.reg r,.imm (4*KeyLayout.flagIndex w)])
  | (g,.alu (.add 64) d [.reg r,.imm 1880064]) =>
    (g,.alu (.add 64) d [.reg r,.imm (4*drawStatus w)])
  | (g,.alu .mov 15 [.imm 1]) => (g,.alu .mov 15 [.imm (count base)])
  | (g,.alu .mov 41 [.imm 124]) => (g,.alu .mov 41 [.imm (4*w)])
  | (g,.alu (.add 64) d [.reg r,.imm 5586952]) =>
    (g,.alu (.add 64) d [.reg r,.imm (16*pitch base w+8)])
  | (g,.alu (.madLo 32) 241 [.reg 40,.imm 0,.imm 208]) =>
    (g,.alu (.madLo 32) 241 [.reg 40,.imm scale,.imm (208-scale)])
  | (g,.alu (.add 64) d [.reg r,.imm 1984]) =>
    (g,.alu (.add 64) d [.reg r,.imm (64*w)])
  | (g,.alu (.shr 64 false) d [.reg r,.imm 0]) =>
    (g,.alu (.shr 64 false) d [.reg r,.imm scale])
  | (g,.st .weak (.sp .global) n (.disp r 64 c) ss) =>
    (g,.st .weak (.sp .global) n (.disp r 64 (requestOffset base w c)) ss)
  | i => i

/-- Separate the shift immediate for the arithmetic proof. -/
def program (scale base w : ℕ) : KDecoded :=
  { decision_first_kernel with body := decision_first_kernel.body.map (specialize scale base w) }

abbrev kernel (base w : ℕ) := program (Decision.shift base) base w

set_option maxRecDepth 400000 in
theorem binary : kernel 2 31 = decision_first_kernel := by rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

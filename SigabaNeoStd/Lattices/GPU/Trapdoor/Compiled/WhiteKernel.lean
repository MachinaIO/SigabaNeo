import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteListing
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteVariantS1
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteVariantS11
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteVariantS12
import SigabaNeoStd.Lattices.GPU.Trapdoor.Interval

/-!
# The white kernel at every supported radix and width

The compiler emits one instruction sequence for the offset of a candidate
at shift 0, one for `1 ≤ s ≤ 10`, a 32-bit load for `s = 11` and a
narrower bit-field insertion for `12 ≤ s`. Only immediates differ inside
each range. Every program is specialized from the decoded sm_89 entry of
the first radix in its range.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

open WorkLayout

/-- The warp guard and the status address depend on the width alone. -/
private def common (w : ℕ) : PInstr → PInstr
  | (g,.alu (.setp .gt 32 false) 14 [.reg 13,.imm _]) =>
    (g,.alu (.setp .gt 32 false) 14 [.reg 13,.imm ((136+w)*1024-1)])
  | (g,.alu (.add 64) d [.reg 5,.imm 1880064]) =>
    (g,.alu (.add 64) d [.reg 5,.imm (4*drawStatus w)])
  | i => i

/-- Immediates of a two-word candidate with a 64-bit load. -/
private def scale (s : ℕ) : PInstr → PInstr
  | (g,.alu (.and 64) 42 [.reg 41,.imm _]) => (g,.alu (.and 64) 42 [.reg 41,.imm (mask s)])
  | (g,.alu (.and 64) 43 [.reg 42,.imm _]) => (g,.alu (.and 64) 43 [.reg 42,.imm (mask s)])
  | (g,.alu (.bfi 64) 44 [a,c,.imm _,.imm _]) =>
    (g,.alu (.bfi 64) 44 [a,c,.imm (21+s),.imm (span s)])
  | (g,.alu (.flt .mul f n .rn x y) 53 [.reg 52,.imm _]) =>
    (g,.alu (.flt .mul f n .rn x y) 53 [.reg 52,.imm (scaleWord s)])
  | (g,.alu (.flt .mul f n .rn x y) 55 [.reg 54,.imm _]) =>
    (g,.alu (.flt .mul f n .rn x y) 55 [.reg 54,.imm (scaleWord s)])
  | (g,.unpack 8 (213::ds) (.imm _)) => (g,.unpack 8 (213::ds) (.imm (2^(22+s))))
  | i => i

def program (s w : ℕ) : KDecoded :=
  { white_kernel with body :=
      if s = 0 then white_kernel.body.map (common w)
      else if s < 11 then white_s1_kernel.body.map (common w ∘ scale s)
      else if s = 11 then white_s11_kernel.body.map (common w)
      else white_s12_kernel.body.map (common w ∘ scale s) }

abbrev kernel (base w : ℕ) := program (Decision.shift base) w

theorem binary : kernel 2 31 = white_kernel := by rfl

theorem ternary : kernel 3 31 = white_s1_kernel := by rfl

theorem narrow : kernel 2049 31 = white_s11_kernel := by rfl

theorem wide : kernel 4097 31 = white_s12_kernel := by rfl

/-! ## One listing for every shift except 11 -/

theorem body_eq {s : ℕ} (w : ℕ) (hs : s ≠ 11) : (program s w).body = listing s w := by
  unfold program listing offsetCode offsetBlock row reserve pace turn
  by_cases h0 : s = 0
  · subst h0
    rfl
  by_cases h1 : s < 11
  · simp only [ite_eq_right h0,ite_eq_left h1]
    rfl
  · simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right hs]
    rfl

/-- Every field except the body is shared by all radices and widths. -/
theorem program_eq {s : ℕ} (w : ℕ) (hs : s ≠ 11) : program s w = model s w := by
  have e : program s w = { white_kernel with body := (program s w).body } := rfl
  rw [e,body_eq w hs]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

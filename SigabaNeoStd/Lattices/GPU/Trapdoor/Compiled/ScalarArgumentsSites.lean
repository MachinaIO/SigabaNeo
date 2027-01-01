import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs

/-!
# Argument block in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arguments
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

def pick (l : List (Src Reg)) (i : ℕ) : Src Reg := l.getD i (.imm 0)

/-- PCs 176 to 242 of `white_kernel`, ending at the product at 243. -/
def white : Site :=
  ⟨176,165,pick [.reg 39,.reg 38,.reg 40,.reg 50,.imm 0,.imm 1,.imm 1,.imm 4194304,
    .reg 162,.reg 163,.reg 164],none,786432⟩

theorem white_code : Code white white_kernel.body := rfl

theorem white_valid : white.Valid := ⟨by decide,fun _ h => (by cases h),by decide⟩

/-! ## Registers -/

/-- The first byte of the value, the bucket, the prefix, the distance, the
three denominator words and the three tie words. Then the frame register, the
range of outputs and the two ends of the block. -/
theorem white_registers :
    (List.range 11).map (white.byte · 0) = [165,173,177,181,189,197,205,213,221,229,237] ∧
    white.out 0 = 253 ∧ white.out 14 = 267 ∧ white.mid = 187 ∧ white.alu = 187 ∧
    white.stop = 243 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## The blocks -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s : Thread}
  {value bucket pre low high a b width ta tb td : ℕ}

def list (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- The white block. The denominator is `1 * 1 * S^2` with `S = 2^22`, and
the distance has no upper half. -/
theorem white_lane (hc : (P.env t).code = white_kernel.body) (safe : s.fault = false)
    (line : s.pc = 176) (r₀ : s.regs 39 = some value) (r₁ : s.regs 38 = some bucket)
    (r₂ : s.regs 40 = some pre) (r₃ : s.regs 50 = some low) (r₈ : s.regs 162 = some ta)
    (r₉ : s.regs 163 = some tb) (r₁₀ : s.regs 164 = some td) :
    ∃ z, Lane P t R M N s z blank ∧
      Exit white (list [value,bucket,pre,low,0,1,1,4194304,ta,tb,td]) s z :=
  lane white_valid white_code hc rfl safe line fun i hi => by
    interval_cases i <;> first | assumption | rfl

/-- The denominator of the white block is `2^44`. -/
theorem white_denominator :
    factor (list [value,bucket,pre,low,0,1,1,4194304,ta,tb,td]) = 1 ∧
    square (list [value,bucket,pre,low,0,1,1,4194304,ta,tb,td]) = 2^44 := by
  constructor <;> norm_num [factor,square,list]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arguments

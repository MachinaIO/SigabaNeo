import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-!
# The three compiled argument blocks in white and gadget

Each certificate compares every decoded instruction of a site with the shared
program. The white kernel passes the constant denominator `{1,1,S}` and a
zero upper half of the distance as immediates and has no carry register to
invalidate. The first gadget site passes two constant factors, the second
passes all three in registers, and both invalidate carry register 40.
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

/-- PCs 439 to 506 of `gadget_kernel`, ending at the product at 507. -/
def gadgetA : Site :=
  ⟨439,386,pick [.reg 210,.reg 209,.reg 211,.reg 242,.reg 243,.imm 1537228672809129301,
    .imm 1,.imm 16,.reg 373,.reg 379,.reg 385],some 40,1572864⟩

theorem gadgetA_code : Code gadgetA gadget_kernel.body := rfl

theorem gadgetA_valid : gadgetA.Valid :=
  ⟨by decide,fun _ h => Option.some.inj h ▸ by decide,by decide⟩

/-- PCs 2902 to 2969 of `gadget_kernel`, ending at the product at 2970. -/
def gadgetB : Site :=
  ⟨2902,2596,pick [.reg 2402,.reg 2415,.reg 2416,.reg 2450,.reg 2451,.reg 2256,.reg 2260,
    .reg 2577,.reg 2583,.reg 2589,.reg 2595],some 40,1835008⟩

theorem gadgetB_code : Code gadgetB gadget_kernel.body := rfl

theorem gadgetB_valid : gadgetB.Valid :=
  ⟨by decide,fun _ h => Option.some.inj h ▸ by decide,by decide⟩

/-! ## Registers -/

/-- The first byte of the value, the bucket, the prefix, the distance, the
three denominator words and the three tie words. Then the frame register, the
range of outputs and the two ends of the block. -/
theorem white_registers :
    (List.range 11).map (white.byte · 0) = [165,173,177,181,189,197,205,213,221,229,237] ∧
    white.out 0 = 253 ∧ white.out 14 = 267 ∧ white.mid = 187 ∧ white.alu = 187 ∧
    white.stop = 243 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetA_registers :
    (List.range 11).map (gadgetA.byte · 0) = [386,394,398,402,410,418,426,434,442,450,458] ∧
    gadgetA.out 0 = 474 ∧ gadgetA.out 14 = 488 ∧ gadgetA.mid = 450 ∧ gadgetA.alu = 451 ∧
    gadgetA.stop = 507 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetB_registers :
    (List.range 11).map (gadgetB.byte · 0) =
      [2596,2604,2608,2612,2620,2628,2636,2644,2652,2660,2668] ∧
    gadgetB.out 0 = 2684 ∧ gadgetB.out 14 = 2698 ∧ gadgetB.mid = 2913 ∧ gadgetB.alu = 2914 ∧
    gadgetB.stop = 2970 :=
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

/-- The first gadget block. The factors `den.a` and `den.b` and the width 16
are constants of the kernel. -/
theorem gadgetA_run {H : Thread → Prop} {W : Loc → Prop}
    (hc : (P.env t).code = gadget_kernel.body) (safe : s.fault = false) (line : s.pc = 439)
    (r₀ : s.regs 210 = some value) (r₁ : s.regs 209 = some bucket)
    (r₂ : s.regs 211 = some pre) (r₃ : s.regs 242 = some low) (r₄ : s.regs 243 = some high)
    (r₈ : s.regs 373 = some ta) (r₉ : s.regs 379 = some tb) (r₁₀ : s.regs 385 = some td)
    (rest : ∀ z, Exit gadgetA
      (list [value,bucket,pre,low,high,1537228672809129301,1,16,ta,tb,td]) s z →
        Choice.Path P t R M N H z W) : Choice.Path P t R M N H s W :=
  run gadgetA_valid gadgetA_code hc safe line (fun i hi => by
    interval_cases i <;> first | assumption | rfl) rest

/-- The second gadget block. Every argument comes from a register. -/
theorem gadgetB_run {H : Thread → Prop} {W : Loc → Prop}
    (hc : (P.env t).code = gadget_kernel.body) (safe : s.fault = false) (line : s.pc = 2902)
    (r₀ : s.regs 2402 = some value) (r₁ : s.regs 2415 = some bucket)
    (r₂ : s.regs 2416 = some pre) (r₃ : s.regs 2450 = some low)
    (r₄ : s.regs 2451 = some high) (r₅ : s.regs 2256 = some a) (r₆ : s.regs 2260 = some b)
    (r₇ : s.regs 2577 = some width) (r₈ : s.regs 2583 = some ta)
    (r₉ : s.regs 2589 = some tb) (r₁₀ : s.regs 2595 = some td)
    (rest : ∀ z, Exit gadgetB (list [value,bucket,pre,low,high,a,b,width,ta,tb,td]) s z →
      Choice.Path P t R M N H z W) : Choice.Path P t R M N H s W :=
  run gadgetB_valid gadgetB_code hc safe line (fun i hi => by
    interval_cases i <;> assumption) rest

/-- The denominator of the white block is `2^44`. -/
theorem white_denominator :
    factor (list [value,bucket,pre,low,0,1,1,4194304,ta,tb,td]) = 1 ∧
    square (list [value,bucket,pre,low,0,1,1,4194304,ta,tb,td]) = 2^44 := by
  constructor <;> norm_num [factor,square,list]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arguments

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillPosDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate

/-!
# The two compiled shapes of decision_refill and their layout constants

Base two compares the eight accumulator words directly. Every other base
loads the tile count as an opaque constant and first shifts the
accumulator right by `Decision.shift`, which adds instructions and
renumbers the later registers. Within one shape only
the workspace offsets, the tile count and the shift amount depend on
the profile.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout

/-- The instruction sequence chosen by the compiler. -/
inductive Shape where
  /-- Base two, where the comparison operand needs no shift. -/
  | binary
  /-- All other bases. -/
  | split
  deriving DecidableEq

open Lean Elab Tactic Meta in
/-- Ask the kernel to check reflexivity of an equality that names the base and
the width of a profile. The elaborator would repeat the evaluation, and
`decide` rejects a goal with local variables. The variables are abstracted
in an auxiliary lemma, so the kernel checks the whole proof. -/
elab "profile_refl" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let_expr Eq _ _ b := t | throwError "expected an equality"
  if t.hasMVar then throwError "expected an equality without metavariables"
  let xs := (← getLCtx).getFVars.filter fun x => t.containsFVar x.fvarId!
  let statement ← mkForallFVars xs t
  if statement.hasFVar then throwError "the variables of the goal depend on other hypotheses"
  let proof ← mkLambdaFVars xs (← mkEqRefl b)
  let n ← withOptions (Elab.async.set · false) do mkAuxLemma [] statement proof
  g.assign (mkAppN (mkConst n) xs)
  replaceMainGoal []

/-- Split a goal into the two shapes, keeping the name bound to each. -/
macro "shapes " s:ident : tactic =>
  `(tactic| (
    cases $s:ident
    on_goal 1 => (let $s : Shape := Shape.binary)
    on_goal 2 => (let $s : Shape := Shape.split)))

/-- Shift the numbers from `k` on by one, past an inserted instruction. -/
@[simp] def bump (k n : ℕ) : ℕ := if n < k then n else n+1

/-- Instruction numbers are written for base two. This gives the
matching position of the other shape. The loop head at 43 first loads
the opaque tile count, which moves every later instruction by one. -/
@[simp] def Shape.pc : Shape → ℕ → ℕ
  | .binary, n => n
  | .split, n => bump 44 <|
    if n < 540 then n else if n < 544 then n+4 else if n < 546 then n+8
    else if n < 548 then n+11 else if n < 550 then n+14 else if n < 552 then n+17
    else if n < 554 then n+20 else if n < 556 then n+23 else if n < 560 then n+26
    else if n < 561 then n+33 else if n < 562 then n+36 else if n < 563 then n+39
    else if n < 564 then n+42 else if n < 565 then n+45 else if n < 574 then n+48
    else if n < 880 then n+71 else if n < 964 then n+73 else if n < 996 then n+70
    else if n < 998 then n+71 else if n < 1093 then n+70 else if n < 1095 then 1163
    else n+68

/-- Register numbers are written for base two. This gives the register
with the same role in the other shape. The opaque tile count takes
register 32. -/
@[simp] def Shape.reg : Shape → ℕ → ℕ
  | .binary, r => r
  | .split, r => bump 32 <|
    if r < 499 then r else if r < 501 then r+4 else if r < 502 then r+8
    else if r < 503 then r+11 else if r < 504 then r+14 else if r < 505 then r+17
    else if r < 506 then r+20 else if r < 507 then r+23 else if r < 739 then r+71
    else if r < 803 then r+73 else if r < 804 then r+46 else if r < 805 then r+39
    else if r < 806 then r+32 else if r < 807 then r+25 else if r < 808 then r+18
    else if r < 809 then r+11 else if r < 822 then r+70 else if r < 823 then r+71
    else if r < 824 then r+45 else if r < 907 then r+70 else if r < 909 then r+6
    else r+68

/-- Byte offsets inside the saved request of the workspace. -/
private def request (base w : ℕ) (c : ℤ) : ℤ :=
  if c = 5608768 then .ofNat (8*(coinIndex base w+0))
  else if c = 5608776 then .ofNat (8*(coinIndex base w+1))
  else if c = 5608784 then .ofNat (8*(coinIndex base w+2))
  else if c = 5608792 then .ofNat (4*(sumIndex base w+0))
  else if c = 5608796 then .ofNat (4*(sumIndex base w+1))
  else if c = 5608800 then .ofNat (4*(sumIndex base w+2))
  else if c = 5608804 then .ofNat (4*(sumIndex base w+3))
  else if c = 5608808 then .ofNat (4*(sumIndex base w+4))
  else if c = 5608812 then .ofNat (4*(sumIndex base w+5))
  else if c = 5608816 then .ofNat (4*(sumIndex base w+6))
  else if c = 5608820 then .ofNat (4*(sumIndex base w+7))
  else if c = 5608824 then .ofNat (4*(sumIndex base w+8))
  else if c = 5608828 then .ofNat (4*(sumIndex base w+9))
  else if c = 5608832 then .ofNat (4*(sumIndex base w+10))
  else if c = 5608836 then .ofNat (4*(sumIndex base w+11))
  else if c = 5608840 then .ofNat (4*(sumIndex base w+12))
  else if c = 5608844 then .ofNat (4*(sumIndex base w+13))
  else if c = 5608848 then .ofNat (4*(sumIndex base w+14))
  else if c = 5608852 then .ofNat (4*(sumIndex base w+15))
  else if c = 5608856 then .ofNat (4*(sumIndex base w+16))
  else if c = 5608860 then .ofNat (4*(sumIndex base w+17))
  else if c = 5608864 then .ofNat (4*(sumIndex base w+18))
  else c

private def specialize (base w : ℕ) : PInstr → PInstr
  | (g,.alu .mov d [.imm 124]) => (g,.alu .mov d [.imm (4*w)])
  | (g,.alu (.setp .gt 32 false) d [.reg r,.imm 123]) =>
    (g,.alu (.setp .gt 32 false) d [.reg r,.imm (4*w-1)])
  | (g,.alu (.mulWide 32 false) d [.reg r,.imm 1984]) =>
    (g,.alu (.mulWide 32 false) d [.reg r,.imm (64*w)])
  | (g,.alu (.add 64) d [.reg r,.imm 1880064]) =>
    (g,.alu (.add 64) d [.reg r,.imm (4*drawStatus w)])
  | (g,.alu (.shr 64 false) d [.reg r,.imm 1]) =>
    (g,.alu (.shr 64 false) d [.reg r,.imm (Decision.shift base)])
  | (g,.ld .weak (.sp .global) 8 ds (.disp r 64 5586952)) =>
    (g,.ld .weak (.sp .global) 8 ds (.disp r 64 (.ofNat (16*pitch base w+8))))
  | (g,.ld .weak (.sp .global) 8 ds (.disp r 64 5586944)) =>
    (g,.ld .weak (.sp .global) 8 ds (.disp r 64 (.ofNat (16*pitch base w))))
  | (g,.ld .weak (.sp .global) 8 ds (.disp r 64 43159616)) =>
    (g,.ld .weak (.sp .global) 8 ds (.disp r 64 (.ofNat (8*Norm.rowIndex w))))
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 1880064)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (.ofNat (4*drawStatus w))))
  | (g,.ld .weak (.sp .global) 4 ds (.disp r 64 c)) =>
    (g,.ld .weak (.sp .global) 4 ds (.disp r 64 (request base w c)))
  | (g,.st .weak (.sp .global) n (.disp r 64 c) ss) =>
    (g,.st .weak (.sp .global) n (.disp r 64 (request base w c)) ss)
  | i => i

/-- The decoded text that fixes the instruction sequence of a shape. -/
def Shape.decoded : Shape → KDecoded
  | .binary => decision_refill_kernel
  | .split => decision_refill_pos_kernel

/-- A shape at the offsets of a profile. -/
def Shape.kernel (σ : Shape) (base w : ℕ) : KDecoded :=
  { σ.decoded with body := σ.decoded.body.map (specialize base w) }

/-- Only base two has a zero shift. -/
def shapeOf (base : ℕ) : Shape := if Decision.shift base = 0 then .binary else .split

def kernel (base w : ℕ) : KDecoded := (shapeOf base).kernel base w

theorem shape_two : shapeOf 2 = .binary := rfl

theorem shape_three : shapeOf 3 = .split := rfl

set_option maxRecDepth 400000 in
theorem binary : kernel 2 31 = decision_refill_kernel := by rfl

set_option maxRecDepth 400000 in
theorem ternary : kernel 3 31 = decision_refill_pos_kernel := by rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

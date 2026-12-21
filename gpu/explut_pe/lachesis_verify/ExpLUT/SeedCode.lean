import ExpLUT.ReduceCode

/-! Accumulator zeroing, register loads and initial addressing in peMul4 after the lane decomposition. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


def initialise : Code := [
  (none,.st .weak (.sp .local) 4 (.disp 39 64 0) [.reg 38,.reg 38]),
  (none,.alu (.add 64) 39 [.reg 39,.imm 8]),
  (none,.alu (.add 32) 40 [.reg 40,.imm 1]),
  (none,.alu (.setp .lt 32 false) 41 [.reg 40,.imm 128]),
  (some (41,true),.bra 39)]
def getZero (i : Nat) : Code :=
  [(none,.ld .weak (.sp .local) 8 [42+i] (.disp 11 64 (8*i)))]
def addressing : Code := [
  (none,.alu (.madLo 32) 106 [.reg 5,.imm 24,.reg 33]),
  (none,.alu (.madLo 32) 107 [.reg 106,.imm 12,.reg 35]),
  (none,.alu (.shl 32) 108 [.reg 107,.imm 1]),
  (none,.alu (.cvt 64 32 true) 109 [.reg 23]),
  (none,.alu (.cvt 64 32 true) 110 [.reg 35]),
  read 111 19 0,(none,.alu .mov 112 [.imm 0])]
def start4 := initialise ++ (unroll getZero 0 64 ++ (addressing ++ reduction))
def mask4 := List.replicate 39 Checked.impossible ++ start4
def fuel4 (pc : Nat) := if pc<115 then 5000 + min (pc-39) 1*9 - pc else rank4 pc
def clearWord (i : Nat) := [Access.localPair 4 (depot+1024+8*i) 0 0]
def getWord (i : Nat) := [Access.read (.sp .local) 8 (depot+1024+8*i) 0]
def Column.seed (p : Column) := unroll clearWord 0 128 ++ (unroll getWord 0 64 ++
  [load p.ring (p.q 0)])

structure Column.Split (p : Column) (s : S) : Prop where
  width : s.regs 0 = some 32
  block : s.regs 1 = some (p.i/32)
  thread : s.regs 2 = some (p.i%32)
  dep : s.regs 3 = some depot
  pkg : s.regs 5 = some p.pkg
  ct : s.regs 7 = some p.ct
  localPtr : s.regs 10 = some depot
  src : s.regs 11 = some (depot+1024)
  dst : s.regs 12 = some (depot+2048)
  work : s.regs 13 = some p.scratch
  ring : s.regs 19 = some p.ring
  row : s.regs 23 = some p.row
  col : s.regs 33 = some p.col
  digit : s.regs 35 = some p.digit
  copy : s.regs 36 = some p.ct
  pk : s.regs 37 = some p.pk
  zero : s.regs 38 = some 0

def Column.Entry (p : Column) (s : S) := p.Split s ∧ s.regs 39 = some (depot+1024) ∧ s.regs 40 = some 0

end Projection
end ExpLUT

import ExpLUT.ProjectCode

/-! The reduction index, choice of compact polynomial, and per-index table address in peMul4. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


def selectCode : Code := [
  (none,.alu (.cvt 16 32 false) 113 [.reg 112]),
  (none,.alu (.and 16) 114 [.reg 113,.imm 255]),
  (none,.alu (.mulWide 16 false) 115 [.reg 114,.imm 43691]),
  (none,.alu (.shr 32 false) 116 [.reg 115,.imm 19]),
  (none,.alu (.cvt 16 32 false) 117 [.reg 116]),
  (none,.alu (.add 32) 118 [.reg 108,.reg 116]),
  (none,.alu (.mulWide 32 true) 119 [.reg 118,.imm 1024]),
  (none,.alu (.add 64) 120 [.reg 36,.reg 119]),
  (none,.alu (.add 64) 121 [.reg 120,.imm 185344]),
  (none,.alu (.mulLo 64) 122 [.reg 109,.imm 2359296]),
  (none,.alu (.add 64) 123 [.reg 37,.reg 122]),
  (none,.alu (.add 64) 124 [.reg 123,.reg 119]),
  (none,.alu (.add 64) 125 [.reg 124,.imm 370688]),
  (none,.alu (.setp .eq 64 true) 126 [.reg 7,.imm 0]),
  (none,.alu .mov 127 [.imm 0]),
  (none,.alu .selp 128 [.reg 125,.reg 121,.reg 126]),
  (none,.alu (.mulLo 16) 129 [.reg 117,.imm 12]),
  (none,.alu (.sub 16) 130 [.reg 113,.reg 129]),
  (none,.alu (.cvt 64 16 false) 131 [.reg 130]),
  (none,.alu (.and 64) 132 [.reg 131,.imm 255])]
def factors : Code := [
  (none,.alu (.shl 64) 137 [.reg 132,.imm 7]),
  (none,.alu (.add 64) 138 [.reg 19,.reg 137]),
  (none,.alu (.add 64) 139 [.reg 138,.imm 5312]),
  read 140 138 5312, read 141 138 5320]
def wiping := MulStage.clear 127 133 128 135 ++ (factors ++ program)
def reduction := selectCode ++ wiping

def Column.offset4 (p : Column) := (p.work.index + p.k/12)*1024
def Column.source (p : Column) := if p.ct=0 then p.pk+p.row*2359296+p.offset4+370688
  else p.ct+p.offset4+185344
def Column.Initial (p : Column) (s : S) := p.work.Start s ∧ s.regs 111 = some (p.q 0)
def Column.Valid (p : Column) := p.Good ∧ p.poly=p.source ∧ p.ct<B ∧ p.work.index < 2^30
def Column.leading (p : Column) := [load p.factors (p.scaleBy 0), load (p.factors+8) (p.weightPre 0)]
def Column.before (p : Column) := unroll Switch.clearAt 0 128 ++ p.leading
def Column.events (p : Column) := p.before ++ (p.trace ++ p.work.events)

def reductionMask := List.replicate 115 Checked.impossible ++ reduction

def rank4 (pc : Nat) := 5000 + min (pc-138) 1*9 + min (pc-157) 4*180 +
    min (pc-714) 10*180 + min (pc-972) 1*9 + min (pc-979) 5*180 +
    min (pc-3234) 1*9 + min (pc-3243) 5*180 - pc

structure Targets (code : Code) : Prop where
  outer : code.drop 115 = reduction
  clear : code.drop 135 = wiping
  col : code.drop 147 = program
  stage : MulStage.Targets 4 code
  tail : MulTail.Targets 4 code

end Projection
end ExpLUT

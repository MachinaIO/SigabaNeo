import ExpLUT.InitGrid
import ExpLUT.Factor
import ExpLUT.Arithmetic

/-! Exact arithmetic blocks, including the reciprocal tail after loading v.
These have total semantics on arbitrary words. On canonical operands
they compute natural modular operations. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

deriving instance DecidableEq for Act

def tailFactor (x w v q : Nat) :=
  let h := hi x v
  add (add h (lo v w)) (sel 1 0 (AluOp.apply (.setp .ge 64 false) [sub x (lo h q),q]))

inductive Arithmetic where
  | sum (d x y q : Nat)
  | diff (d x y q : Nat)
  | shoup (d x w t q : Nat)
  | recip (d x w v q : Nat)

namespace Arithmetic

def safe : Arithmetic → Bool
  | .sum d x y q => decide (x < d ∧ y < d ∧ q < d)
  | .diff d x y q => decide (x < d ∧ y < d ∧ q < d)
  | .shoup d x w t q => decide (x < d ∧ w < d ∧ t < d ∧ q < d)
  | .recip d x w v q => decide (x < d ∧ w < d ∧ v < d ∧ q < d)

def expand : Arithmetic → List Act
  | .sum d x y q =>
    [.alu (.add 64) (d+0) [.reg y,.reg x],
     .alu (.setp .lt 64 false) (d+1) [.reg (d+0),.reg q],
     .alu .selp (d+2) [.imm 0,.reg q,.reg (d+1)],
     .alu (.sub 64) (d+3) [.reg (d+0),.reg (d+2)]]
  | .diff d x y q =>
    [.alu (.add 64) (d+0) [.reg x,.reg q],
     .alu (.sub 64) (d+1) [.reg (d+0),.reg y],
     .alu (.setp .lt 64 false) (d+2) [.reg (d+1),.reg q],
     .alu .selp (d+3) [.imm 0,.reg q,.reg (d+2)],
     .alu (.sub 64) (d+4) [.reg (d+1),.reg (d+3)]]
  | .shoup d x w t q =>
    [.alu (.mulHi 64 false) (d+0) [.reg x,.reg t],
     .alu (.mulLo 64) (d+1) [.reg x,.reg w],
     .alu (.mulLo 64) (d+2) [.reg (d+0),.reg q],
     .alu (.sub 64) (d+3) [.reg (d+1),.reg (d+2)],
     .alu (.setp .lt 64 false) (d+4) [.reg (d+3),.reg q],
     .alu .selp (d+5) [.imm 0,.reg q,.reg (d+4)],
     .alu (.sub 64) (d+6) [.reg (d+3),.reg (d+5)]]
  | .recip d x w v q =>
    [.alu (.mulHi 64 false) (d+0) [.reg x,.reg v],
     .alu (.mulLo 64) (d+1) [.reg v,.reg w],
     .alu (.add 64) (d+2) [.reg (d+0),.reg (d+1)],
     .alu (.mulLo 64) (d+3) [.reg (d+0),.reg q],
     .alu (.sub 64) (d+4) [.reg x,.reg (d+3)],
     .alu (.setp .ge 64 false) (d+5) [.reg (d+4),.reg q],
     .alu .selp (d+6) [.imm 1,.imm 0,.reg (d+5)],
     .alu (.add 64) (d+7) [.reg (d+2),.reg (d+6)]]

def last : Arithmetic → Nat
  | .sum d _ _ _ => d+3
  | .diff d _ _ _ => d+4
  | .shoup d _ _ _ _ => d+6
  | .recip d _ _ _ _ => d+7

def wordValue (z : Data) : Arithmetic → Nat
  | .sum _ x y q => ExpLUT.sum (z.reg x) (z.reg y) (z.reg q)
  | .diff _ x y q => ExpLUT.diff (z.reg x) (z.reg y) (z.reg q)
  | .shoup _ x w t q => ExpLUT.shoup (z.reg x) (z.reg w) (z.reg t) (z.reg q)
  | .recip _ x w v q => ExpLUT.InitPTX.Verify.tailFactor (z.reg x) (z.reg w) (z.reg v) (z.reg q)

def value (z : Data) (g : Arithmetic) : Nat :=
  match g with
  | .sum _ x y q =>
    if (z.reg x) < (z.reg q) ∧ (z.reg y) < (z.reg q) ∧ 2*(z.reg q) < B then
      ((z.reg x)+(z.reg y))%(z.reg q) else wordValue z g
  | .diff _ x y q =>
    if (z.reg x) < (z.reg q) ∧ (z.reg y) < (z.reg q) ∧ 2*(z.reg q) < B then
      ((z.reg x)+(z.reg q)-(z.reg y))%(z.reg q) else wordValue z g
  | .shoup _ x w t q =>
    if (z.reg x) < (z.reg q) ∧ (z.reg w) < (z.reg q) ∧ 2*(z.reg q) < B ∧ (z.reg t) = (z.reg w)*B/(z.reg q) then
      (z.reg x)*(z.reg w)%(z.reg q) else wordValue z g
  | .recip _ x w v q =>
    if (z.reg w) < (z.reg q) ∧ (z.reg q) < 2^31 ∧ (z.reg v) < B ∧ B%(z.reg q) < (z.reg q) ∧ (z.reg v)*(z.reg q)+B%(z.reg q) = B ∧ (z.reg x) = lo (B%(z.reg q)) (z.reg w) then
      (z.reg w)*B/(z.reg q) else wordValue z g

theorem value_eq (z : Data) (g : Arithmetic) : value z g = wordValue z g := by
  cases g <;> rw [value] <;> split
  · rename_i h; symm; unfold wordValue; exact sum_eq h.1 h.2.1 h.2.2
  · rfl
  · rename_i h; symm; unfold wordValue; exact diff_eq h.1 h.2.1 h.2.2
  · rfl
  · rename_i h; symm; rw [wordValue,h.2.2.2]; exact shoup_eq h.1 h.2.1 h.2.2.1
  · rfl
  · rename_i h; symm; rw [wordValue,h.2.2.2.2.2]; exact factor_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  · rfl

theorem binary (z : Data) (p : Args) (op : AluOp) (i a b : Reg) :
    z.exec p (.alu op i [.reg a,.reg b]) = z.putReg i (op.apply [z.reg a,z.reg b]) := rfl
theorem choose (z : Data) (p : Args) (i a b : Reg) :
    z.exec p (.alu .selp i [.imm 0,.reg a,.reg b]) =
      z.putReg i (sel 0 (z.reg a) (z.reg b)) := rfl
theorem carry (z : Data) (p : Args) (i b : Reg) :
    z.exec p (.alu .selp i [.imm 1,.imm 0,.reg b]) =
      z.putReg i (sel 1 0 (z.reg b)) := rfl
theorem same (z : Data) (i v : Nat) : (z.putReg i v).reg i = v := by
  simp [Data.reg,Data.putReg,put]
theorem prev (z : Data) (i j v : Nat) (h : j ≠ i) : (z.putReg i v).reg j = z.reg j := by
  simp [Data.reg,Data.putReg,put,h]

def eval (g : Arithmetic) (p : Args) (z : Data) : Data :=
  (g.expand.dropLast.foldl (fun u a => u.exec p a) z).putReg g.last (value z g)

theorem eval_ok {g : Arithmetic} (h : g.safe) (p : Args) (z : Data) :
    g.eval p z = g.expand.foldl (fun u a => u.exec p a) z := by
  rw [eval,value_eq]
  cases g <;> simp only [safe,decide_eq_true_eq] at h
  all_goals
    simp (disch := omega) only [expand,last,List.dropLast_cons_cons,List.dropLast_singleton,
      List.foldl_cons,List.foldl_nil,binary,choose,carry,same,prev]
    rfl

end Arithmetic

end Verify
end ExpLUT.InitPTX

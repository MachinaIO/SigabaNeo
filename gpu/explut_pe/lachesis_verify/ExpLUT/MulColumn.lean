import ExpLUT.MulLane

/-! Reconstruct the flat lane from its block and thread, then recover the column with the two compiled signed multipliers. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulTail
open ProductNTT
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


open Switch (depot)
variable {p : Lane} {s : S} {e : E} {tr cut tail}

def head (L : Nat) : Code :=
  let base : Code := [(none,.alu (.add 64) (localBase L) [.reg 3,.imm 0])]
  let first := if L = 4 then 3674 else 3094
  (if L = 4 then base else []) ++ tid first ++
  divide (first+4) (first+3) (Digit.magic L) (Digit.shift L) ++
  (if L = 4 then [] else base)

def xreg (L : Nat) := if L = 4 then 3681 else 3101
def remCode (L : Nat) : Code :=
  let r := loadR L - 6
  divide r (xreg L) (Digit.magic L) (Digit.shift L+1) ++
  [(none,.alu (.mulLo 32) (r+4) [.reg (r+3),.imm (6*L)]),
   (none,.alu (.sub 32) (r+5) [.reg (xreg L),.reg (r+4)])]

private theorem size (ok : p.Ready) : p.i < 1764 := by
  have a := ok.active
  have b := ok.count
  rcases ok.shape with h|h <;> rw [h] at b <;> omega

private theorem quotient (ok : p.Ready) (fixed : p.Fixed s)
    (cont : ∀ t : S, p.Fixed t → t.regs (localBase p.L) = some depot →
      t.regs (xreg p.L) = some (p.i/(3*p.L)) → Cert e cut t tail tr) :
    Cert e cut s (head p.L ++ tail) tr := by
  have a := fixed.width
  have b := fixed.block
  have d := fixed.thread
  have dep := fixed.dep
  have small := size ok
  have mad : AluOp.apply (.madLo 32) [p.i/32,32,p.i%32] = p.i := by
    change (p.i/32*32+p.i%32)%2^32 = _; omega
  have dv := (product_div small ok.shape).2
  rcases ok.shape with h|h
  · rw [h] at dv ⊢
    simp only [Digit.divideValue] at dv
    simp only [head,tid,divide,localBase,ite_true,List.cons_append,List.nil_append]
    iterate 5 lowerALU
    simp only [show ∀ x, AluOp.apply .mov [x] = x from fun _ => rfl]
    rw [mad]
    iterate 4 lowerALU
    rw [dv]
    apply cont
    · apply mul_frame fixed
      intro i hi _ _; simp (disch := omega) only [nextReg,peek]
    · rw [h]
      simp (disch := omega) only [localBase,ite_true,nextReg,peek,atReg]; rfl
    · rw [h]
      simp (disch := omega) only [xreg,ite_true,nextReg,atReg]
  · rw [h] at dv ⊢
    simp only [Digit.divideValue] at dv
    simp only [head,tid,divide,localBase,ite_eq_right (by decide : ¬(7:Nat)=4),List.cons_append,List.nil_append]
    iterate 4 lowerALU
    simp only [show ∀ x, AluOp.apply .mov [x] = x from fun _ => rfl]
    rw [mad]
    iterate 4 lowerALU
    rw [dv]
    lowerALU
    apply cont
    · apply mul_frame fixed
      intro i hi _ _; simp (disch := omega) only [nextReg,peek]
    · rw [h]
      simp (disch := omega) only [localBase,ite_eq_right (by decide : ¬(7:Nat)=4),nextReg,atReg]; rfl
    · rw [h]
      simp (disch := omega) only [xreg,ite_eq_right (by decide : ¬(7:Nat)=4),nextReg,peek,atReg]

end MulTail
open MulTail
open Switch (depot)

theorem mul_column {p : Lane} {s : S} {e : E} {tr cut tail}
    (ok : p.Ready) (fixed : p.Fixed s)
    (cont : ∀ t : S, p.Fixed t → t.regs (localBase p.L) = some depot →
      t.regs (loadR p.L-1) = some p.col → Cert e cut t tail tr) :
    Cert e cut s (column p.L ++ tail) tr := by
  have eq : column p.L = MulTail.head p.L ++ remCode p.L := by
    simp only [column,MulTail.head,remCode,xreg,List.append_assoc]
  rw [eq,List.append_assoc]
  apply MulTail.quotient ok fixed
  intro u old base x
  have sz : xreg p.L < loadR p.L-6 ∧ localBase p.L < loadR p.L-6 ∧ 111 < loadR p.L-6 :=
    by rcases ok.shape with h|h <;> rw [h] <;> decide
  have small := MulTail.size ok
  have dv := (product_div (x := p.i/(3*p.L)) ((Nat.div_le_self _ _).trans_lt small) ok.shape).1
  simp only [Digit.divideValue] at dv
  simp only [remCode,divide,List.cons_append,List.nil_append]
  iterate 4 lowerALU
  rw [dv]
  iterate 2 lowerALU
  rw [show AluOp.apply (.sub 32) [p.i/(3*p.L),AluOp.apply (.mulLo 32) [p.i/(3*p.L)/(6*p.L),6*p.L]] =
      p.col by
    simp [AluOp.apply,ofInt,Lane.col]
    rcases ok.shape with h|h <;> rw [h] <;> omega]
  apply cont
  · apply mul_frame old
    intro i hi _ _; simp (disch := omega) only [nextReg,peek]
  · simp (disch := omega) only [nextReg,peek,base]
  · rw [show loadR p.L-1 = loadR p.L-6+5 by omega]
    simp only [nextReg,atReg]

#print axioms mul_column
end ExpLUT

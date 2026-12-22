import ExpLUT.DigitRound

/-! The helper schedule reuses both the digit register and its sign flag.
The last input has already been centered when this block starts. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Digit (InRange pick nextWord)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


def step (d x f a y : Nat) : Code := [
  (none,.alu (.and 64) d [.reg x,.imm 1023]),
  (none,.alu (.sub 64) (d+1) [.reg x,.reg d]),
  (none,.alu (.shr 64 true) (d+2) [.reg (d+1),.imm 63]),
  (none,.alu (.shr 64 false) (d+3) [.reg (d+2),.imm 54]),
  (none,.alu (.add 64) (d+4) [.reg (d+1),.reg (d+3)]),
  (none,.alu (.shr 64 false) (d+5) [.reg (d+4),.imm 10]),
  (none,.alu (.setp .gt 64 false) (d+6) [.reg d,.imm 512]),
  (none,.alu (.setp .eq 64 true) (d+7) [.reg d,.imm 512]),
  (none,.alu (.and 64) (d+8) [.reg (d+5),.imm 1]),
  (none,.alu (.setp .eq 64 false) (d+9) [.reg (d+8),.imm 1]),
  (none,.alu (.and 1) (d+10) [.reg (d+7),.reg (d+9)]),
  (none,.alu (.or 1) f [.reg (d+6),.reg (d+10)]),
  (none,.alu (.or 64) a [.reg d,.imm 18446744073709550592]),
  (none,.alu .selp y [.reg a,.reg d,.reg f])]

def more (q d x y c n pc : Nat) : Code :=
  [(none,.alu (.sub 64) q [.reg x,.reg y]),
   (none,.alu (.setp .eq 16 true) (q+1) [.reg c,.imm n]),
   (some (q+1,true),.bra pc),
   (none,.alu (.shr 64 true) (q+2) [.reg q,.imm 63]),
   (none,.alu (.shr 64 false) (q+3) [.reg (q+2),.imm 54]),
   (none,.alu (.add 64) (q+4) [.reg q,.reg (q+3)]),
   (none,.alu (.shr 64 true) d [.reg (q+4),.imm 10])]

def rounding (d x c pc : Nat) : Code :=
  step d x (d+11) (d+12) (d+13) ++
  more (d+14) (d+19) x (d+13) c 1 pc ++
  step (d+20) (d+19) (d+11) (d+31) (d+13) ++
  more (d+32) (d+37) (d+19) (d+13) c 2 pc ++
  step (d+38) (d+37) (d+11) (d+49) (d+13)

private theorem stepOK {s : S} {e : E} {d x f a y b : Nat} {z : Int} {tail tr cut}
    (small : InRange z) (hx : x < d ∧ x ≠ f ∧ x ≠ y) (hf : f < d ∨ f = d+11) (ha : d+10 < a)
    (af : a ≠ f) (hy : y ≠ f) (bb : b ≤ d ∧ b ≤ f ∧ b ≤ y)
    (input : s.regs x = some (ofInt 64 z))
    (cont : ∀ t : S, (∀ i : Nat, i < b → t.regs i = s.regs i) → t.regs x = s.regs x →
        t.regs f = some (if balanced z < 0 then 1 else 0) →
        t.regs y = some (ofInt 64 (balanced z)) → Cert e cut t tail tr) :
    Cert e cut s (step d x f a y ++ tail) tr := by
  simp only [step,List.cons_append,List.nil_append]
  iterate 14 lowerALU
  refine cont _ ?_ ?_ ?_ ?_
  · intro i hi; simp (disch := omega) only [nextReg,peek]
  · simp (disch := omega) only [nextReg,peek]
  · simp (disch := omega) only [nextReg,peek,atReg]
    exact congrArg some (digit_words small).2.1
  · simp only [nextReg,atReg]
    exact congrArg some (digit_words small).1

private theorem proceed {s : S} {e : E} {q d x y c b j n pc : Nat} {z : Int} {tail rest tr cut}
    (small : InRange z) (h : x < q ∧ y < q ∧ c < q ∧ b ≤ q ∧ d = q+5)
    (limit : j < 4 ∧ n < 4) (jump : e.code.drop pc = rest)
    (input : s.regs x = some (ofInt 64 z)) (out : s.regs y = some (ofInt 64 (balanced z)))
    (count : s.regs c = some j)
    (done : ∀ t : S, j = n → (∀ i : Nat, i < q → t.regs i = s.regs i) → Cert e cut t rest tr)
    (cont : ∀ t : S, j ≠ n → (∀ i : Nat, i < b → t.regs i = s.regs i) →
       t.regs d = some (ofInt 64 (quotient z)) → Cert e cut t tail tr) :
    Cert e cut s (more q d x y c n pc ++ tail) tr := by
  simp only [more,List.cons_append,List.nil_append]
  iterate 2 lowerALU
  rw [show AluOp.apply (.setp .eq 16 true) [j,n] = if j = n then 1 else 0 by
    simp [AluOp.apply,Cmp.on,Cmp.test,toInt]; split_ifs <;> omega]
  by_cases test : j = n
  · rw [ite_eq_left test]
    apply Cert.take
    · simp only [nextReg,atReg]
    rw [jump]
    refine done _ test ?_
    intro i hi; simp (disch := omega) only [nextReg,peek]
  · rw [ite_eq_right test]
    apply Cert.skip
    · simp only [nextReg,atReg]
    iterate 4 lowerALU
    refine cont _ test ?_ ?_
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · simp only [nextReg,atReg]
      exact congrArg some (digit_words small).2.2

end Helper
open Helper
open Digit (InRange pick)

theorem helper_round {s : S} {e : E} {d x c j pc : Nat} {z : Int} {tail tr cut}
    (small : InRange z) (hx : x < d) (hc : c < d) (hj : j < 3)
    (jump : e.code.drop pc = tail) (input : s.regs x = some (ofInt 64 z)) (count : s.regs c = some (j+1))
    (cont : ∀ t : S, (∀ i : Nat, i < d → t.regs i = s.regs i) →
        t.regs (d+11) = some (if pick z j < 0 then 1 else 0) →
        t.regs (d+13) = some (ofInt 64 (pick z j)) → Cert e cut t tail tr) :
    Cert e cut s (Helper.rounding d x c pc ++ tail) tr := by
  simp only [Helper.rounding,List.append_assoc]
  refine stepOK (b := d) small (by omega) (.inr rfl) (by omega) (by omega) (by omega) (by omega) input ?_
  intro t low _ sign val
  refine proceed (b := d) small (by omega) (by omega) jump ((low _ hx).trans input)
    val ((low _ hc).trans count) ?_ ?_
  · intro v eq keep
    have : j = 0 := by omega
    subst j
    exact cont _ (fun i hi => (keep i (by omega)).trans (low i hi))
      ((keep _ (by omega)).trans sign) ((keep _ (by omega)).trans val)
  intro v ne save q
  have small' := (digit_bounds z small).2.2
  refine stepOK (b := d) small' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) q ?_
  intro w keep saved flag out
  have prev (i) (hi : i < d) := (keep i hi).trans ((save i hi).trans (low i hi))
  refine proceed (b := d) small' (by omega) (by omega) jump
    (saved.trans q) out ((prev _ hc).trans count) ?_ ?_
  · intro a eq same
    have : j = 1 := by omega
    subst j
    exact cont _ (fun i hi => (same i (by omega)).trans (prev i hi))
      ((same _ (by omega)).trans flag) ((same _ (by omega)).trans out)
  intro a ne' same q'
  have last : j = 2 := by omega
  subst j
  refine stepOK (b := d) (digit_bounds _ small').2.2 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) q' ?_
  intro b final _ bit word
  exact cont _ (fun i hi => (final i hi).trans ((same i hi).trans (prev i hi))) bit word

#print axioms helper_round
end ExpLUT

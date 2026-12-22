import ExpLUT.HelperLoop
import ExpLUT.DigitIndex

/-! Helper guard, digit-column division, and initialization of the accumulator. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


def Lane.Start (p : Lane) (s : S) :=
  s.regs 0 = some 32 ∧ s.regs 1 = some (p.i/32) ∧ s.regs 2 = some (p.i%32) ∧
  s.regs 3 = some depot ∧ s.regs (if p.L = 4 then 8 else 4) = some p.online.toNat ∧
  (p.L = 4 → s.regs 7 = some (depot+17592186044416))

def Lane.Pre (p : Lane) (s : S) :=
  p.Start s ∧ s.regs (ringReg p.L) = some p.ring ∧
  (p.L = 7 → s.regs 12 = some depot ∧ s.regs 13 = some (depot+bytes p.L) ∧
    s.regs 14 = some (depot+2*bytes p.L)) ∧
  s.regs (if p.L = 4 then 20 else 19) = some p.i

def Lane.Begins (p : Lane) (s : S) :=
  p.Pre s ∧ s.regs (if p.L = 4 then 27 else 26) = some p.col ∧
  s.regs (if p.L = 4 then 28 else 27) = some p.product ∧
  s.regs (if p.L = 4 then 29 else 28) = some p.src

def zreg (L : Nat) := if L = 4 then 31 else 29
def creg (L : Nat) := if L = 4 then 32 else 31

def Lane.Clearing (p : Lane) (i : Nat) (s : S) :=
  p.Begins s ∧ s.regs (zreg p.L) = some 0 ∧ s.regs 30 = some (depot+bytes p.L+8*i) ∧
  s.regs (creg p.L) = some i

end Helper
open Helper

theorem Helper.mad {i : Nat} (small : i < 2^31) :
    AluOp.apply (.madLo 32) [i/32,32,i%32] = i := by
  change (i/32*32+i%32)%2^32 = _
  omega

theorem Helper.checkGuard {p : Lane} {s : S} {e : E} {tail tr}
    (hi : p.i < 2^31) (hn : p.count < 2^31) (tgt : Targets p.L e.code)
    (shape : p.L = 4 ∨ p.L = 7) (start : p.Start s)
    (cont : ∀ t, p.i < p.count → p.Pre t →
      t.regs (if p.L = 4 then 13 else 9) = some p.product →
      t.regs (if p.L = 4 then 14 else 10) = some p.src → Cert e (fun _ => False) t tail tr)
    (early : p.count ≤ p.i → tr = []) :
    Cert e (fun _ => False) s (guard p.L ++ tail) (p.args ++ tr) := by
  obtain ⟨a,b,c,d,f,g⟩ := start
  have exit := tgt.exit
  rcases shape with h|h
  · rw [h] at exit ⊢
    simp [exitPC] at exit
    simp [guard,guard4,Lane.args]
    iterate 4 (apply Cert.load rfl)
    iterate 5 lowerALU
    simp only [show ∀ x, AluOp.apply .mov [x] = x from fun _ => rfl]
    rw [mad hi]
    lowerALU
    rw [show AluOp.apply (.setp .ge 32 true) [p.i,p.count] = (if p.i < p.count then 0 else 1) by
      simp [AluOp.apply,Cmp.on,Cmp.test,toInt]; split_ifs <;> omega]
    split
    next active =>
      apply Cert.skip rfl
      apply cont _ active
      · simp [Lane.Pre,Lane.Start,h,ringReg] at f g ⊢
        simp (disch := omega) only [nextReg,peek,atReg,a,b,c,d,f,g]
        decide

      · rw [h]; rfl
      · rw [h]; rfl
    next inactive =>
      rw [early (by omega)]
      exact Cert.early rfl rfl exit
  · rw [h] at exit ⊢
    simp [exitPC] at exit
    simp [guard,guard7,Lane.args]
    iterate 4 (apply Cert.load rfl)
    iterate 8 lowerALU
    simp only [show ∀ x, AluOp.apply .mov [x] = x from fun _ => rfl]
    rw [mad hi]
    lowerALU
    rw [show AluOp.apply (.setp .ge 32 true) [p.i,p.count] = (if p.i < p.count then 0 else 1) by
      simp [AluOp.apply,Cmp.on,Cmp.test,toInt]; split_ifs <;> omega]
    split
    next active =>
      apply Cert.skip rfl
      apply cont _ active
      · simp [Lane.Pre,Lane.Start,h,ringReg] at f g ⊢
        simp (disch := omega) only [nextReg,peek,atReg,a,b,c,d,f]
        decide
      · rw [h]; rfl
      · rw [h]; rfl
    next inactive =>
      rw [early (by omega)]
      exact Cert.early rfl rfl exit

theorem Helper.prepare {p : Lane} {s : S} {e : E} {tail tr cut}
    (ok : p.Ready) (pre : p.Pre s)
    (mat : s.regs (if p.L = 4 then 13 else 9) = some p.product)
    (src : s.regs (if p.L = 4 then 14 else 10) = some p.src)
    (cont : ∀ t, p.Clearing 0 t → Cert e cut t tail tr) :
    Cert e cut s (init p.L ++ tail) tr := by
  have small := (helper_sizes ok (k := 0) (by rcases ok.shape with h|h <;> omega)).1
  have div := (digit_div (x := p.i) (by omega) ok.shape).1
  have rem : AluOp.apply (.sub 32) [p.i,AluOp.apply (.mulLo 32) [p.i/(6*p.L),6*p.L]] = p.col := by
    simp [AluOp.apply,ofInt,Lane.col]
    rcases ok.shape with h|h <;> rw [h] <;> omega
  obtain ⟨st,ring,localBase,idx⟩ := pre
  have dep := st.2.2.2.1
  rcases ok.shape with h|h
  · rw [h]
    simp [h,Digit.divideValue,Digit.magic,Digit.shift] at idx mat src div rem

    simp [init,init4]
    iterate 4 lowerALU
    rw [div]
    iterate 2 lowerALU
    rw [rem]
    iterate 5 lowerALU
    apply cont
    simp [Lane.Clearing,Lane.Begins,Lane.Pre,Lane.Start,h,ringReg,zreg,creg] at st ring localBase ⊢
    simp (disch := omega) only [nextReg,peek,atReg,idx]
    exact ⟨⟨⟨st,ring,trivial⟩,trivial,rfl,rfl⟩,rfl,rfl,rfl⟩
  · rw [h]
    simp [h,Digit.divideValue,Digit.magic,Digit.shift] at idx mat src div rem
    have base := (localBase h).2.1
    simp [init,init7]
    iterate 4 lowerALU
    rw [div]
    iterate 2 lowerALU
    rw [rem]
    iterate 5 lowerALU
    apply cont
    simp [Lane.Clearing,Lane.Begins,Lane.Pre,Lane.Start,h,ringReg,zreg,creg] at st ring localBase ⊢
    simp (disch := omega) only [nextReg,peek,atReg,idx]
    exact ⟨⟨⟨st,ring,localBase,trivial⟩,trivial,rfl,rfl⟩,rfl,rfl,rfl⟩

#print axioms Helper.mad
#print axioms Helper.checkGuard
#print axioms Helper.prepare
end ExpLUT

import ExpLUT.MacALU
import ExpLUT.MulLane

/-! The pointwise peMul accumulation. The left operand is a complete forward tower and the right operand is read directly in the frequency domain. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Point
open Mac (Row)
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


def product (r : Row) (i : Nat) := r.a.forward i*r.y i % r.a.q
def updated (r : Row) (i : Nat) := (r.acc i + product r i) % r.a.q
def pre (r : Row) (i : Nat) := factor (r.y i) r.a.q r.recip r.residue

def sumInto (d x y q w : Nat) : Code := [
  (none,.alu (.add 64) d [.reg y,.reg x]),
  (none,.alu (.setp .lt 64 false) (d+1) [.reg d,.reg q]),
  (none,.alu .selp (d+2) [.imm 0,.reg q,.reg (d+1)]),
  (none,.alu (.sub 64) w [.reg d,.reg (d+2)])]

def term (d a x y u q w : Nat) := Switch.mulCode d x y u q ++ sumInto (d+7) a (d+6) q w

private theorem into {s : S} {e : E} {tail rest cut} {d x y q w X Y Q : Nat}
    (bq : q < d) (hx : s.regs x = some X) (hy : s.regs y = some Y) (hq : s.regs q = some Q)
    (cont : ∀ t : S, (∀ i : Nat, i < d → i ≠ w → t.regs i = s.regs i) →
      t.regs w = some (sum X Y Q) → Cert e cut t tail rest) :
    Cert e cut s (sumInto d x y q w ++ tail) rest := by
  simp only [sumInto,List.cons_append,List.nil_append]
  iterate 4 lowerALU
  refine cont _ ?_ ?_
  · intro i hi ne; simp (disch := omega) only [nextReg,peek]
  · simp only [nextReg,atReg]; rfl

end Point
open Point
open Mac (Row)

theorem point_value {r : Row} (ok : r.Good) {i : Nat} (hi : i < 16) :
    sum (r.acc i) (shoup (r.a.forward i) (r.y i) (pre r i) r.a.q) r.a.q = updated r i ∧
    updated r i < B := by
  have hx : r.a.forward i < r.a.q := (switch_bounds ok.left).2.1 false 4 i
  have hy := ok.right i hi
  have eq := factor_eq hy ok.small ok.carry ok.low ok.div
  unfold pre
  rw [eq,shoup_eq hx hy ok.left.2.1,sum_eq (ok.sum i hi) (Nat.mod_lt _ ok.left.1) ok.left.2.1]
  exact ⟨rfl,(Nat.mod_lt _ ok.left.1).trans (ok.small.trans (by decide))⟩

theorem point_term {s : S} {e : E} {tail rest cut} {r : Row} {i d a x y u q w : Nat}
    (ok : r.Good) (hi : i < 16)
    (ba : a < d) (bx : x < d) (by' : y < d) (bu : u < d) (bq : q < d)
    (ha : s.regs a = some (r.acc i)) (hx : s.regs x = some (r.a.forward i))
    (hy : s.regs y = some (r.y i)) (hu : s.regs u = some (pre r i)) (hq : s.regs q = some r.a.q)
    (cont : ∀ t : S, (∀ z : Nat, z < d → z ≠ w → t.regs z = s.regs z) →
      t.regs w = some (updated r i) → Cert e cut t tail rest) :
    Cert e cut s (term d a x y u q w ++ tail) rest := by
  rw [term,List.append_assoc]
  refine Switch.mulBlock bx by' bu bq hx hy hu hq (rest := rest) ?_
  intro t _ low value
  refine Point.into (by omega : q < d+7) ((low a ba).trans ha) value ((low q bq).trans hq) ?_
  intro v keep out
  rw [(point_value ok hi).1] at out
  exact cont v (fun z hz ne => (keep z (by omega) ne).trans (low z hz)) out

#print axioms point_value
#print axioms point_term

namespace Point

structure Layout where
  ring : Nat
  digits : Nat
  first : Nat
  q : Nat
  frac : Nat
  qoff : Nat
  roff : Nat
  voff : Nat
  yoff : Nat

def Layout.Valid (l : Layout) : Prop :=
  l.ring < l.first ∧ l.digits < l.first ∧ l.first+6 < l.frac ∧ l.q < l.frac ∧
  (l.q < l.first ∨ l.q = l.first+7) ∧ l.q ≠ l.ring ∧ l.q ≠ l.digits

structure Data where
  ring : Nat
  digits : Nat

def Inputs (s : S) (l : Layout) (p : Data) :=
  s.regs l.ring = some p.ring ∧ s.regs l.digits = some p.digits

def Table (s : S) (l : Layout) (r : Row) :=
  s.regs (l.first+1) = some r.residue ∧ s.regs (l.first+3) = some r.recip ∧
  s.regs l.q = some r.a.q

def load (d a off : Nat) : Guard Reg × Instr Reg := (none,.ld .weak (.sp .global) 8 [d] (.disp a 64 off))
def read (a off v : Nat) := Access.read (.sp .global) 8 (address a off) v

def firstCode (l : Layout) : Code :=
  let d := l.first
  let f := l.frac
  [load d l.digits l.yoff, load (d+1) l.ring l.roff,
   (none,.alu (.mulLo 64) (d+2) [.reg (d+1),.reg d]),load (d+3) l.ring l.voff,
   (none,.alu (.mulHi 64 false) (d+4) [.reg (d+2),.reg (d+3)]),
   (none,.alu (.mulLo 64) (d+5) [.reg (d+3),.reg d]),
   (none,.alu (.add 64) (d+6) [.reg (d+4),.reg (d+5)]),load l.q l.ring l.qoff,
   (none,.alu (.mulLo 64) f [.reg (d+4),.reg l.q]),
   (none,.alu (.sub 64) (f+1) [.reg (d+2),.reg f]),
   (none,.alu (.setp .ge 64 false) (f+2) [.reg (f+1),.reg l.q]),
   (none,.alu .selp (f+3) [.imm 1,.imm 0,.reg (f+2)]),
   (none,.alu (.add 64) (f+4) [.reg (d+6),.reg (f+3)])]

def firstAccess (l : Layout) (p : Data) (r : Row) :=
  [read p.digits l.yoff (r.y 0),read p.ring l.roff r.residue,
    read p.ring l.voff r.recip,read p.ring l.qoff r.a.q]

def follow (l : Layout) (i d : Nat) : Code :=
  [load d l.digits (l.yoff+8*i),
   (none,Instr.alu (.mulLo 64) (d+1) [.reg (l.first+1),.reg d])] ++
    Mac.factorTail (d+2) (d+1) (l.first+3) d l.q

def followAccess (l : Layout) (p : Data) (r : Row) (i : Nat) :=
  [read p.digits (l.yoff+8*i) (r.y i)]

end Point
end ExpLUT

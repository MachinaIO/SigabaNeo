import ExpLUT.MacMath
import ExpLUT.SwitchALU

/-! Exact factor tail and repeated reductions in the shared multiply schedule.
The load of the reciprocal separates the low product from this block. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Mac
open Switch (Tower width exponent Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


def factorTail (d t v y q : Nat) : Code := [
  (none,.alu (.mulHi 64 false) d [.reg t,.reg v]),
  (none,.alu (.mulLo 64) (d+1) [.reg v,.reg y]),
  (none,.alu (.add 64) (d+2) [.reg d,.reg (d+1)]),
  (none,.alu (.mulLo 64) (d+3) [.reg d,.reg q]),
  (none,.alu (.sub 64) (d+4) [.reg t,.reg (d+3)]),
  (none,.alu (.setp .ge 64 false) (d+5) [.reg (d+4),.reg q]),
  (none,.alu .selp (d+6) [.imm 1,.imm 0,.reg (d+5)]),
  (none,.alu (.add 64) (d+7) [.reg (d+2),.reg (d+6)])]

def reduceCode (d a q : Nat) : Code := [
  (none,.alu (.setp .lt 64 false) d [.reg a,.reg q]),
  (none,.alu .selp (d+1) [.imm 0,.reg q,.reg d]),
  (none,.alu (.sub 64) (d+2) [.reg a,.reg (d+1)])]

def productCode (d x y u q : Nat) := Switch.mulCode d x y u q ++ reduceCode (d+7) (d+6) q

def sumCode (d x y q : Nat) : Code :=
  (none,Instr.alu (.add 64) d [.reg y,.reg x]) :: reduceCode (d+1) d q

end Mac
open Mac
open Switch (Gives)

theorem Mac.factorBlock {s : S} {d t v y q R V Y Q : Nat}
    (bt : t < d) (_bv : v < d) (_by : y < d) (bq : q < d)
    (ht : s.regs t = some (lo R Y)) (hv : s.regs v = some V)
    (hy : s.regs y = some Y) (hq : s.regs q = some Q) :
    Gives s d (factorTail d t v y q) [] (fun u => u.regs (d+7) = some (factor Y Q V R)) := by
  intro e cut tail rest cont
  simp only [factorTail,List.cons_append,List.nil_append]
  iterate 8 lowerALU
  refine cont _ rfl ?_ ?_
  · intro r hr; simp (disch := omega) only [nextReg,peek]
  · simp only [nextReg,atReg]; rfl

theorem Mac.productBlock {s : S} {d x y u q X Y U Q : Nat}
    (bx : x < d) (by' : y < d) (_bu : u < d) (bq : q < d)
    (hx : s.regs x = some X) (hy : s.regs y = some Y)
    (hu : s.regs u = some U) (hq : s.regs q = some Q) :
    Gives s d (productCode d x y u q) [] (fun t => t.regs (d+9) = some (red (shoup X Y U Q) Q)) := by
  intro e cut tail rest cont
  simp only [productCode,Switch.mulCode,reduceCode,List.cons_append,List.nil_append]
  iterate 10 lowerALU
  refine cont _ rfl ?_ ?_
  · intro r hr; simp (disch := omega) only [nextReg,peek]
  · simp only [nextReg,atReg]; rfl

theorem Mac.sumBlock {s : S} {d x y q X Y Q : Nat}
    (_bx : x < d) (_by : y < d) (bq : q < d)
    (hx : s.regs x = some X) (hy : s.regs y = some Y) (hq : s.regs q = some Q) :
    Gives s d (sumCode d x y q) [] (fun t => t.regs (d+3) = some (sum X Y Q)) := by
  intro e cut tail rest cont
  simp only [sumCode,reduceCode,List.cons_append,List.nil_append]
  iterate 4 lowerALU
  refine cont _ rfl ?_ ?_
  · intro r hr; simp (disch := omega) only [nextReg,peek]
  · simp only [nextReg,atReg]; rfl

#print axioms Mac.factorBlock
#print axioms Mac.productBlock
#print axioms Mac.sumBlock
end ExpLUT

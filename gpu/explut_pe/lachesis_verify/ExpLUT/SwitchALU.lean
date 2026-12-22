import ExpLUT.SwitchMath

/-! Production instruction groups with a frame rule for the lower
registers. The final DIF defers the sum's subtraction until after the
Shoup product so its register order differs from the first three. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace Switch

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]

private theorem atReg (s : S) (d x : Nat) :
    (s.set d x).regs d = some x := by simp [TState.set]

private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl


macro "lowerALU" : tactic => `(tactic| (
  apply Cert.alu
  · simp (disch := omega) only [TState.val,List.mapM_cons,List.mapM_nil,nextReg,atReg,peek, *]
    rfl
  · rfl
  · rfl))

def Gives (s : S) (d : Nat) (code : Code) (tr : List Access) (post : S → Prop) :=
  ∀ {e : E} {cut : S → Prop} {tail : Code} {rest : List Access},
    (∀ t : S, t.pc = s.pc+code.length → (∀ i < d, t.regs i = s.regs i) →
      post t → Cert e cut t tail rest) →
    Cert e cut s (code ++ tail) (tr ++ rest)

def mulCode (d x w u q : Nat) : Code := [
    (none,.alu (.mulHi 64 false) d [.reg x,.reg u]),
    (none,.alu (.mulLo 64) (d+1) [.reg x,.reg w]),
    (none,.alu (.mulLo 64) (d+2) [.reg d,.reg q]),
    (none,.alu (.sub 64) (d+3) [.reg (d+1),.reg (d+2)]),
    (none,.alu (.setp .lt 64 false) (d+4) [.reg (d+3),.reg q]),
    (none,.alu .selp (d+5) [.imm 0,.reg q,.reg (d+4)]),
    (none,.alu (.sub 64) (d+6) [.reg (d+3),.reg (d+5)])]

end Switch
open Switch

theorem Switch.mulBlock {s : S} {d x w u q X W U Q : Nat}
    (bx : x < d) (bw : w < d) (_bu : u < d) (bq : q < d)
    (hx : s.regs x = some X)
    (hw : s.regs w = some W)
    (hu : s.regs u = some U)
    (hq : s.regs q = some Q) :
    Gives s d (mulCode d x w u q) [] (fun t =>
        t.regs (d+6) = some (shoup X W U Q)) := by
  intro e cut tail rest cont
  simp only [mulCode,List.cons_append,List.nil_append]
  iterate 7 lowerALU
  refine cont _ rfl ?_ ?_
  · intro r hr
    simp (disch := omega) only [nextReg,atReg,peek]
  · simp (disch := omega) only [nextReg,atReg,peek]
    rfl

#print axioms Switch.mulBlock
namespace Switch

def fwdCode (d x y w u q : Nat) : Code := [
    (none,.alu (.add 64) d [.reg x,.reg q]),
    (none,.alu (.sub 64) (d+1) [.reg d,.reg y]),
    (none,.alu (.setp .lt 64 false) (d+2) [.reg (d+1),.reg q]),
    (none,.alu .selp (d+3) [.imm 0,.reg q,.reg (d+2)]),
    (none,.alu (.sub 64) (d+4) [.reg (d+1),.reg (d+3)]),
    (none,.alu (.add 64) (d+5) [.reg y,.reg x]),
    (none,.alu (.setp .lt 64 false) (d+6) [.reg (d+5),.reg q]),
    (none,.alu .selp (d+7) [.imm 0,.reg q,.reg (d+6)]),
    (none,.alu (.sub 64) (d+8) [.reg (d+5),.reg (d+7)]),
    (none,.alu (.mulHi 64 false) (d+9) [.reg (d+4),.reg u]),
    (none,.alu (.mulLo 64) (d+10) [.reg (d+4),.reg w]),
    (none,.alu (.mulLo 64) (d+11) [.reg (d+9),.reg q]),
    (none,.alu (.sub 64) (d+12) [.reg (d+10),.reg (d+11)]),
    (none,.alu (.setp .lt 64 false) (d+13) [.reg (d+12),.reg q]),
    (none,.alu .selp (d+14) [.imm 0,.reg q,.reg (d+13)]),
    (none,.alu (.sub 64) (d+15) [.reg (d+12),.reg (d+14)])]

end Switch
open Switch

theorem Switch.fwdBlock {s : S} {d x y w u q X Y W U Q : Nat}
    (bx : x < d) (by' : y < d) (bw : w < d) (_bu : u < d) (bq : q < d)
    (hx : s.regs x = some X)
    (hy : s.regs y = some Y)
    (hw : s.regs w = some W)
    (hu : s.regs u = some U)
    (hq : s.regs q = some Q) :
    Gives s d (fwdCode d x y w u q) [] (fun t =>
        t.regs (d+8) = some (sum X Y Q) ∧
        t.regs (d+15) = some (shoup (diff X Y Q) W U Q)) := by
  intro e cut tail rest cont
  simp only [fwdCode,List.cons_append,List.nil_append]
  iterate 16 lowerALU
  refine cont _ rfl ?_ ?_
  · intro r hr
    simp (disch := omega) only [nextReg,atReg,peek]
  · simp (disch := omega) only [nextReg,atReg,peek]
    exact ⟨rfl,rfl⟩

#print axioms Switch.fwdBlock
namespace Switch

def revCode (d x y w u q : Nat) : Code := [
    (none,.alu (.mulHi 64 false) d [.reg y,.reg u]),
    (none,.alu (.mulLo 64) (d+1) [.reg y,.reg w]),
    (none,.alu (.mulLo 64) (d+2) [.reg d,.reg q]),
    (none,.alu (.sub 64) (d+3) [.reg (d+1),.reg (d+2)]),
    (none,.alu (.setp .lt 64 false) (d+4) [.reg (d+3),.reg q]),
    (none,.alu .selp (d+5) [.imm 0,.reg q,.reg (d+4)]),
    (none,.alu (.sub 64) (d+6) [.reg (d+3),.reg (d+5)]),
    (none,.alu (.add 64) (d+7) [.reg x,.reg q]),
    (none,.alu (.sub 64) (d+8) [.reg (d+7),.reg (d+6)]),
    (none,.alu (.setp .lt 64 false) (d+9) [.reg (d+8),.reg q]),
    (none,.alu .selp (d+10) [.imm 0,.reg q,.reg (d+9)]),
    (none,.alu (.sub 64) (d+11) [.reg (d+8),.reg (d+10)]),
    (none,.alu (.add 64) (d+12) [.reg (d+6),.reg x]),
    (none,.alu (.setp .lt 64 false) (d+13) [.reg (d+12),.reg q]),
    (none,.alu .selp (d+14) [.imm 0,.reg q,.reg (d+13)]),
    (none,.alu (.sub 64) (d+15) [.reg (d+12),.reg (d+14)])]

end Switch
open Switch

theorem Switch.revBlock {s : S} {d x y w u q X Y W U Q : Nat}
    (bx : x < d) (by' : y < d) (bw : w < d) (_bu : u < d) (bq : q < d)
    (hx : s.regs x = some X)
    (hy : s.regs y = some Y)
    (hw : s.regs w = some W)
    (hu : s.regs u = some U)
    (hq : s.regs q = some Q) :
    Gives s d (revCode d x y w u q) [] (fun t =>
        t.regs (d+15) = some (sum X (shoup Y W U Q) Q) ∧
        t.regs (d+11) = some (diff X (shoup Y W U Q) Q)) := by
  intro e cut tail rest cont
  simp only [revCode,List.cons_append,List.nil_append]
  iterate 16 lowerALU
  refine cont _ rfl ?_ ?_
  · intro r hr
    simp (disch := omega) only [nextReg,atReg,peek]
  · simp (disch := omega) only [nextReg,atReg,peek]
    exact ⟨rfl,rfl⟩

#print axioms Switch.revBlock
namespace Switch

def flushCode (d x y w u q : Nat) : Code := [
    (none,.alu (.add 64) d [.reg x,.reg q]),
    (none,.alu (.sub 64) (d+1) [.reg d,.reg y]),
    (none,.alu (.setp .lt 64 false) (d+2) [.reg (d+1),.reg q]),
    (none,.alu .selp (d+3) [.imm 0,.reg q,.reg (d+2)]),
    (none,.alu (.sub 64) (d+4) [.reg (d+1),.reg (d+3)]),
    (none,.alu (.add 64) (d+5) [.reg y,.reg x]),
    (none,.alu (.setp .lt 64 false) (d+6) [.reg (d+5),.reg q]),
    (none,.alu .selp (d+7) [.imm 0,.reg q,.reg (d+6)]),
    (none,.alu (.mulHi 64 false) (d+8) [.reg (d+4),.reg u]),
    (none,.alu (.mulLo 64) (d+9) [.reg (d+4),.reg w]),
    (none,.alu (.mulLo 64) (d+10) [.reg (d+8),.reg q]),
    (none,.alu (.sub 64) (d+11) [.reg (d+9),.reg (d+10)]),
    (none,.alu (.setp .lt 64 false) (d+12) [.reg (d+11),.reg q]),
    (none,.alu .selp (d+13) [.imm 0,.reg q,.reg (d+12)]),
    (none,.alu (.sub 64) (d+14) [.reg (d+11),.reg (d+13)]),
    (none,.alu (.sub 64) (d+15) [.reg (d+5),.reg (d+7)])]

end Switch
open Switch

theorem Switch.flushBlock {s : S} {d x y w u q X Y W U Q : Nat}
    (bx : x < d) (by' : y < d) (bw : w < d) (_bu : u < d) (bq : q < d)
    (hx : s.regs x = some X)
    (hy : s.regs y = some Y)
    (hw : s.regs w = some W)
    (hu : s.regs u = some U)
    (hq : s.regs q = some Q) :
    Gives s d (flushCode d x y w u q) [] (fun t =>
        t.regs (d+15) = some (sum X Y Q) ∧
        t.regs (d+14) = some (shoup (diff X Y Q) W U Q)) := by
  intro e cut tail rest cont
  simp only [flushCode,List.cons_append,List.nil_append]
  iterate 16 lowerALU
  refine cont _ rfl ?_ ?_
  · intro r hr
    simp (disch := omega) only [nextReg,atReg,peek]
  · simp (disch := omega) only [nextReg,atReg,peek]
    exact ⟨rfl,rfl⟩

#print axioms Switch.flushBlock
namespace Switch

end Switch
end ExpLUT

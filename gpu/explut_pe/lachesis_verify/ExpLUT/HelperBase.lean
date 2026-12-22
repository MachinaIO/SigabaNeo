import ExpLUT.HelperLane
import ExpLUT.HelperTargets

/-! Actual helper row and tower pointer arithmetic. The small profile uses
a generic address round trip for the local sum pointer. -/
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


def Lane.Frame (p : Lane) (s : S) :=
  s.regs 0 = some 32 ∧ s.regs 1 = some (p.i/32) ∧ s.regs 2 = some (p.i%32) ∧
  s.regs 3 = some depot ∧
  s.regs (if p.L = 4 then 8 else 4) = some p.online.toNat ∧
  s.regs (ringReg p.L) = some p.ring ∧
  s.regs (if p.L = 4 then 28 else 27) = some p.product ∧
  s.regs (if p.L = 4 then 29 else 28) = some p.src ∧
  s.regs (if p.L = 4 then 34 else 33) = some p.off ∧
  s.regs (if p.L = 4 then 35 else 34) = some p.col ∧
  (p.L = 4 → s.regs 7 = some (depot+17592186044416)) ∧
  (p.L = 7 → s.regs 12 = some depot ∧ s.regs 13 = some (depot+bytes p.L) ∧
    s.regs 14 = some (depot+2*bytes p.L))

def kReg (L : Nat) := if L = 4 then 36 else 35
def Lane.Indexed (p : Lane) (k : Nat) (s : S) :=
  p.Frame s ∧ s.regs (kReg p.L) = some k ∧ s.regs (kReg p.L+1) = some k

def temp (L : Nat) := if L = 4 then 1089 else 1190
def laneReg (L : Nat) := if L = 4 then 1088 else 1185
def Lane.AtTower (p : Lane) (k j : Nat) (s : S) :=
  p.Indexed k s ∧ s.regs (laneReg p.L) = some (p.off+k) ∧
  s.regs (Mac.Base.limb.reg p.L) = some j ∧
  (p.L = 4 → s.regs 1082 = some (depot+17592186044416+1024))

end Helper
open Helper

theorem helper_frame {p : Lane} {k} {s t : S} (st : p.Indexed k s)
    (eq : ∀ i : Nat, i < 40 → t.regs i = s.regs i) : p.Indexed k t := by
  unfold Lane.Indexed Lane.Frame
  have a : kReg p.L+1 < 40 := by unfold kReg; split <;> decide
  have b : ringReg p.L < 40 := by unfold ringReg; split <;> decide
  simp (disch := (try split_ifs) <;> omega) only [eq]
  exact st

theorem helper_base {p : Lane} {k j} {s : S} {e : E} {cut tail tr}
    (ok : p.Ready) (hk : k < 6*p.L) (hj : j < p.L) (st : p.AtTower k j s)
    (cont : ∀ t : S, (∀ i : Nat, i < Helper.temp p.L → t.regs i = s.regs i) →
       Mac.Known (p.addr k j) (p.row k j) t (Mac.initial p.L) → Cert e cut t tail tr) :
    Cert e cut s (Helper.base p.L ++ tail) tr := by
  obtain ⟨frame,off,idx,prev⟩ := st
  obtain ⟨_,_,_,dep,_,ring,_,src,_,_,small,large⟩ := frame.1
  have lt := (helper_sizes ok hk).1
  have lt' := (helper_sizes ok hk).2.2.2.2
  have room := ok.source k hk
  have sm : p.off + k < 126 := by unfold Lane.off; omega
  unfold Lane.origin Helper.bytes Switch.bytes B at room
  have shift : AluOp.apply (.mulWide 32 true) [j,128] = 128*j := by
    change ofInt 64 (toInt 32 j * 128) = _
    have h : j < 7 := by rcases ok.shape with a|a <;> omega
    unfold ofInt toInt; split <;> omega
  rcases ok.shape with h|h
  · have r7 := small h
    have cur := prev h
    rw [h] at room idx src ring off hj cont ⊢
    simp only [Helper.base,base4,Mac.Base.reg,ringReg,laneReg,ite_true,List.cons_append,List.nil_append] at idx src ring off ⊢
    iterate 13 lowerALU
    rw [shift]
    refine cont _ ?_ ?_
    · intro i hi; change i < 1089 at hi; simp (disch := omega) only [nextReg,peek]
    simp [Mac.Known,Mac.initial,Mac.Base.reg,Mac.first,Mac.Wire.value,Mac.Addr.atBase,Lane.addr]
    simp (disch := omega) only [nextReg,peek,atReg,ring,idx]
    unfold Lane.origin Helper.bytes Switch.bytes
    rw [h]
    simp [AluOp.apply,Cmp.on,Cmp.test,ofInt,Nat.shiftLeft_eq,Helper.depot,Switch.depot]
    omega
  · obtain ⟨a,b,c⟩ := large h
    rw [h] at room idx src ring off hj b c cont ⊢
    simp only [Helper.base,base7,Mac.Base.reg,ringReg,laneReg,show ¬(7:Nat) = 4 by decide,
      ite_false,List.cons_append,List.nil_append] at idx src ring off ⊢
    iterate 6 lowerALU
    rw [shift]
    refine cont _ ?_ ?_
    · intro i hi; change i < 1190 at hi; simp (disch := omega) only [nextReg,peek]
    simp [Mac.Known,Mac.initial,Mac.Base.reg,Mac.first,Mac.Wire.value,Mac.Addr.atBase,Lane.addr]
    simp (disch := omega) only [nextReg,peek,atReg,ring,idx,b]
    unfold Lane.origin Helper.bytes Switch.bytes
    rw [h]
    simp [AluOp.apply,Helper.depot,Switch.depot]
    omega

#print axioms helper_frame
#print axioms helper_base
end ExpLUT

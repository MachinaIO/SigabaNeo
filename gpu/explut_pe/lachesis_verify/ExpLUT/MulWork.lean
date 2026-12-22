import ExpLUT.MulStageCode

/-! Mathematical inputs and exact access schedule of the peMul update. The converted polynomial and previous frequency accumulator are inputs to this stage. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


structure MulUpdate extends MulTail.Lane where
  k : Nat
  dc : Nat → Nat → Nat
  ys : Nat → Nat → Nat
  track : Bool := false

def MulUpdate.line (p : MulUpdate) (j : Nat) : Row :=
  ⟨⟨p.q j,p.root j,p.scale j,0,p.dc j⟩,p.ys j,p.acc j,B / p.q j,B % p.q j⟩
def MulUpdate.next (p : MulUpdate) : MulTail.Lane :=
  {p.toLane with acc := fun j => Point.updated (p.line j)}

structure MulUpdate.Good (p : MulUpdate) : Prop where
  ready : p.toLane.Ready
  k : p.k < 6*p.L
  q : ∀ j < p.L, 1 < p.q j ∧ p.q j < 2^31
  x : ∀ j < p.L, ∀ i < 16, p.dc j i < p.q j
  y : ∀ j < p.L, ∀ i < 16, p.ys j i < p.q j

def MulUpdate.index (p : MulUpdate) := ((p.pkg*24+p.col)*12+p.digit)*2
def MulUpdate.Pointers (p : MulUpdate) (s : S) :=
  p.track = true → s.regs 7 = some p.ct ∧ s.regs 36 = some p.ct ∧
    s.regs 37 = some p.pk ∧ s.regs 108 = some p.index

def MulUpdate.Fixed (p : MulUpdate) (s : S) :=
  p.toLane.Base s ∧ s.regs 10 = some depot ∧ s.regs (dcCopy p.L).dest = some (depot+fwdBase p.L) ∧
    (p.L = 7 → s.regs 14 = some (depot+5488)) ∧ s.regs (kreg p.L) = some p.k ∧ p.Pointers s
def MulUpdate.Start (p : MulUpdate) (s : S) :=
  p.Fixed s ∧ (p.L=4 → ∀ i : Nat, i<64 → s.regs (42+i) = some (p.input i))
def MulUpdate.End (p : MulUpdate) (s : S) :=
  p.Fixed s ∧ (p.L=4 → s.regs 111 = some (p.q 0)) ∧
    (p.L=4 → ∀ i : Nat, i<64 → s.regs (42+i) = some (p.next.input i))

def MulUpdate.converted (p : MulUpdate) (i : Nat) := if i<16*p.L then p.dc (i/16) (i%16) else 0
def MulUpdate.spectrum (p : MulUpdate) (i : Nat) :=
  if i<16*p.L then (p.line (i/16)).a.forward (i%16) else 0
def MulUpdate.digits (p : MulUpdate) := p.scratch+(p.digit*(6*p.L)+p.k)*bytes p.L
def MulUpdate.params (p : MulUpdate) (j : Nat) : ProductNTT.Params :=
  ⟨depot+fwdBase p.L+128*j,depot+128*j,p.ring,j⟩
def MulUpdate.stageF (p : MulUpdate) (j : Nat) :=
  ProductNTT.trace (setup p.L) (p.params j) (p.line j).a
def MulUpdate.data4 (p : MulUpdate) : Point.Data := ⟨p.ring,p.digits⟩
def MulUpdate.data7 (p : MulUpdate) (j : Nat) : Point.Data := ⟨p.ring+8*j,p.digits+128*j⟩
def MulUpdate.point4 (p : MulUpdate) (j : Nat) := Point.events4 p.data4 (p.line j) j
def MulUpdate.point7 (p : MulUpdate) (j : Nat) :=
  Point.read7 (Point.old7 j) 0 (p.acc j 0) :: Point.events7 (p.data7 j) (p.line j) j

def gather (x : Nat → Nat) (i : Nat) := [Access.read (.sp .local) 8 (depot+8*i) (x i)]
def stash (x : Nat → Nat) (a i : Nat) := [Access.localWord (depot+a+8*i) (x i)]
def copy (x : Nat → Nat) (a n : Nat) := unroll (gather x) 0 n ++ unroll (stash x a) 0 n
def MulUpdate.grab (p : MulUpdate) (i : Nat) := gather p.spectrum (63-i)
def MulUpdate.small (p : MulUpdate) := unroll p.grab 0 64 ++ unroll p.point4 0 4
def MulUpdate.large (p : MulUpdate) := copy p.spectrum 5488 224 ++ (unroll Switch.clearAt 0 224 ++
    (unroll p.point7 0 7 ++ copy p.next.input 1904 224))
def MulUpdate.point (p : MulUpdate) := if p.L=4 then p.small else p.large
def MulUpdate.events (p : MulUpdate) := copy p.converted (fwdBase p.L) (words p.L) ++
  (unroll Switch.clearAt 0 (words p.L) ++ (unroll p.stageF 0 p.L ++ p.point))

def after (L : Nat) := repeatK L ++ MulTail.program L
def pointTail (L : Nat) := point L ++ after L
def fwdTail (L : Nat) := forward L ++ pointTail L
def zeroTail (L : Nat) := fwdClear L ++ fwdTail L
def startTail (L : Nat) := (dcCopy L).code (words L) ++ zeroTail L
def macTail := pointLoop ++ (accCopy.code 224 ++ after 7)
def clearTail := pointClear ++ macTail

structure Targets (L : Nat) (code : Code) : Prop where
  begin : code.drop (startPC L) = startTail L
  zero : code.drop (zeroPC L) = zeroTail L
  fwd : code.drop (fwdPC L) = fwdTail L
  clear : L=7 → code.drop clearPC = clearTail
  mac : L=7 → code.drop pointPC = macTail

end MulStage
open MulStage
open Switch (words bytes)

theorem stage_line {p : MulUpdate} (ok : p.Good) {j : Nat} (hj : j < p.L) : (p.line j).Good := by
  have prev := ok.ready.good j hj
  have q := ok.q j hj
  exact ⟨⟨prev.1,prev.2.1,prev.2.2.1,prev.2.2.2.1,ok.x j hj⟩,ok.y j hj,prev.2.2.2.2,q.2,
    Nat.div_lt_self (by decide : 0 < B) q.1,Nat.mod_lt _ prev.1,Nat.div_add_mod' B (p.q j)⟩

theorem stage_ready {p : MulUpdate} (ok : p.Good) : p.next.Ready := by
  obtain ⟨a,b,c,d,e,f,g⟩ := ok.ready
  refine ⟨a,b,c,d,e,f,?_⟩
  intro j hj
  have r := g j hj
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,fun _ _ => Nat.mod_lt _ r.1⟩

theorem stage_bounds {p : MulUpdate} (ok : p.Good) (i : Nat) :
    p.converted i < B ∧ p.spectrum i < B := by
  unfold MulUpdate.converted MulUpdate.spectrum
  split
  next h =>
    have g := stage_line ok (j := i/16) (by omega)
    have q : (p.line (i/16)).a.q < B := g.small.trans (by decide)
    exact ⟨(g.left.2.2.2.2 (i%16) (by omega)).trans q,((switch_bounds g.left).2.1 false 4 _).trans q⟩
  next => exact ⟨by decide,by decide⟩

theorem stage_digits {p : MulUpdate} (ok : p.Good) : p.digits+bytes p.L ≤ B := by
  have room := ok.ready.room
  have hk := ok.k
  unfold MulTail.Lane.dst at room
  unfold MulUpdate.digits MulTail.Lane.digit
  rcases ok.ready.shape with h|h <;> rw [h] at room hk ⊢ <;>
    simp [MulTail.span,bytes] at room ⊢ <;> omega

theorem stage_fixed {p : MulUpdate} {s t : S} (fixed : p.Fixed s)
    (same : ∀ i : Nat, i < 113 → (i < 42 ∨ 106 ≤ i ∨ p.L≠4) → i ≠ 111 → t.regs i = s.regs i) :
    p.Fixed t := by
  obtain ⟨⟨f,ring,src⟩,dep,dest,big,k,side⟩ := fixed
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · cases f
    constructor <;> rw [same] <;> first | assumption |
      (by_cases h : p.L=4 <;> simp [MulTail.work,MulTail.rowR,MulTail.digitR,h])
  · rw [same,ring] <;> (by_cases h : p.L=4 <;> simp [MulTail.root,MulTail.c,ProductNTT.Spec.reg,h])
  · intro h; rw [same,src h] <;> simp
  · rw [same,dep] <;> simp
  · rw [same,dest] <;> (by_cases h : p.L=4 <;> simp [dcCopy,h])
  · intro h; rw [same,big h] <;> simp
  · rw [same,k] <;> (by_cases h : p.L=4 <;> simp [kreg,h])
  · intro enabled
    rw [same 7 (by decide) (Or.inl (by decide)) (by decide),same 36 (by decide) (Or.inl (by decide)) (by decide),
      same 37 (by decide) (Or.inl (by decide)) (by decide),same 108 (by decide) (Or.inr (Or.inl (by decide))) (by decide)]
    exact side enabled

theorem stage_frame {p : MulUpdate} {s t : S} (start : p.Start s)
    (same : ∀ i : Nat, i < 113 → t.regs i = s.regs i) : p.Start t :=
  ⟨stage_fixed start.1 (fun i h _ _ => same i h),
    fun h i hi => (same _ (by omega)).trans (start.2 h i hi)⟩

#print axioms stage_line
#print axioms stage_ready
#print axioms stage_bounds
#print axioms stage_digits
#print axioms stage_fixed
#print axioms stage_frame
end ExpLUT

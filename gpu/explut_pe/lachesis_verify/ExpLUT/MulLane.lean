import ExpLUT.MulCode

/-! Inverse NTT of the accumulated frequency products. The four-limb schedule spills its sums, the seven-limb schedule already has them in local memory. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulTail
open ProductNTT
open Switch (Tower unroll Gives)


open Switch (bytes words depot)

structure Lane where
  L : Nat
  pre : Code
  ring : Nat
  pk : Nat
  ct : Nat
  scratch : Nat
  pkg : Nat
  count : Nat
  i : Nat
  q : Nat → Nat
  root : Nat → Nat
  scale : Nat → Nat
  acc : Nat → Nat → Nat

def Lane.tower (p : Lane) (j : Nat) : Tower :=
  ⟨p.q j,p.root j,p.scale j,0,p.acc j⟩
def Lane.params (p : Lane) (j : Nat) : Params :=
  ⟨depot+source p.L+128*j,depot+128*j,p.ring,j⟩
def Lane.row (p : Lane) := p.i/(3*p.L)/(6*p.L)
def Lane.col (p : Lane) := p.i/(3*p.L)%(6*p.L)
def Lane.digit (p : Lane) := p.i%(3*p.L)
def Lane.dst (p : Lane) := p.scratch + span p.L
def Lane.offset (p : Lane) := p.i * bytes p.L
def Lane.output (p : Lane) (i : Nat) :=
  if i < 16*p.L then inverse (p.tower (i/16)) (i%16) else 0
def Lane.input (p : Lane) (i : Nat) :=
  if i < 16*p.L then p.acc (i/16) (i%16) else 0
def Lane.spillAt (p : Lane) (i : Nat) := [Access.localWord (depot+1024+8*i) (p.input i)]
def Lane.initAt (p : Lane) := if p.L = 4 then unroll p.spillAt 0 128 else []
def Lane.round (p : Lane) (j : Nat) := ProductNTT.trace (c p.L) (p.params j) (p.tower j)
def Lane.grabAt (p : Lane) (i : Nat) := [Access.read (.sp .local) 8 (depot+8*i) (p.output i)]
def Lane.storeAt (p : Lane) (i : Nat) := [Access.write (p.dst+p.offset+8*i) (p.output i)]
def Lane.trace (p : Lane) := p.initAt ++ (unroll Switch.clearAt 0 (words p.L) ++
  (unroll p.round 0 p.L ++ (unroll p.grabAt 0 (words p.L) ++ unroll p.storeAt 0 (words p.L))))

structure Lane.Ready (p : Lane) : Prop where
  shape : p.L = 4 ∨ p.L = 7
  size : p.pre.length = beginPC p.L
  active : p.i < p.count
  count : p.count ≤ 2*(3*p.L)*(6*p.L)
  table : p.ring+16000 ≤ B
  room : p.dst+p.offset+bytes p.L ≤ B
  good : ∀ j < p.L, (p.tower j).Good

structure Lane.Fixed (p : Lane) (s : S) : Prop where
  width : s.regs 0 = some 32
  block : s.regs 1 = some (p.i/32)
  thread : s.regs 2 = some (p.i%32)
  dep : s.regs 3 = some depot
  work : s.regs (MulTail.work p.L) = some p.scratch
  row : s.regs (rowR p.L) = some p.row
  digit : s.regs (digitR p.L) = some p.digit

def Lane.Base (p : Lane) (s : S) :=
  p.Fixed s ∧ s.regs (MulTail.root p.L) = some p.ring ∧ (p.L=7 → s.regs 12 = some (depot+1904))
def Lane.Start (p : Lane) (s : S) :=
  p.Base s ∧ (p.L=4 → ∀ i : Nat, i < 64 → s.regs (42+i) = some (p.input i))
def Lane.Wiping (p : Lane) (i : Nat) (s : S) :=
  p.Base s ∧ s.regs (temp p.L) = some (depot+8*i) ∧ s.regs (MulTail.count p.L) = some i
def Lane.Inverting (p : Lane) (j : Nat) (s : S) :=
  p.Fixed s ∧ s.regs (ctr p.L) = some j ∧
  s.regs (src p.L) = some (depot+source p.L+128*j) ∧
  s.regs (MulTail.dst p.L) = some (depot+128*j) ∧
  s.regs (MulTail.root p.L) = some (p.ring+512*j) ∧
  s.regs (qreg p.L) = some (p.ring+8*j) ∧
  s.regs (norm p.L) = some (p.ring+16*j)

structure Targets (L : Nat) (body : Code) : Prop where
  lead : body.drop (beginPC L) = program L
  wipe : body.drop (clearPC L) = wipeTail L
  tower : body.drop (invPC L) = invTail L

end MulTail
open MulTail
open Switch (bytes words depot)

theorem mul_frame {p : Lane} {s t : S} (fixed : p.Fixed s)
    (same : ∀ i : Nat, i < 111 → i ≠ 12 → i ≠ root p.L → t.regs i = s.regs i) : p.Fixed t := by
  cases fixed
  constructor <;> rw [same] <;> first | assumption | by_cases he : p.L = 4 <;> simp [digitR,rowR,root,work,c,ProductNTT.Spec.reg,he]

theorem mul_base {p : Lane} {s t : S} (base : p.Base s)
    (same : ∀ i : Nat, i < 111 → t.regs i = s.regs i) : p.Base t := by
  refine ⟨mul_frame base.1 (fun i h _ _ => same i h),?_,fun h => ?_⟩
  · rw [same _ (by by_cases he : p.L = 4 <;> simp [root,c,ProductNTT.Spec.reg,he]),base.2.1]
  · rw [same _ (by decide),base.2.2 h]

theorem mul_bound {p : Lane} (ok : p.Ready) (i : Nat) : p.input i < B ∧ p.output i < B := by
  unfold Lane.input Lane.output
  split
  next h =>
    have good := ok.good (i/16) (by omega)
    have small : (p.tower (i/16)).q < B := by have := good.2.1; omega
    exact ⟨lt_trans (good.2.2.2.2 _ (by omega)) small,lt_trans (Nat.mod_lt _ good.1) small⟩
  next => exact ⟨by decide,by decide⟩

#print axioms mul_frame
#print axioms mul_base
#print axioms mul_bound
end ExpLUT

import ExpLUT.InitTemplates

/-! Concrete destination geometry. In particular the target written by
key generation is one field inside each sampler input. The stride is much
larger than the written prefix. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def Mode.shape (a : Mode) (steps : Nat) : Shape := ⟨a.L,a.rows,steps⟩
theorem Mode.dense (a : Mode) {steps : Nat} (hs : steps = 1 ∨ steps = 2) :
    (a.shape steps).dense := by
  refine ⟨?_,hs⟩
  cases h : a.wide <;> simp [shape,L,rows,h]

def Mode.out (a : Mode) (p : Dense.Layout) (steps : Nat) (st : Stage) :=
  Dense.targets p (a.shape steps) st a.task.op a.n

def Mode.lane (a : Mode) (p : Dense.Layout) (steps : Nat) (st : Stage) (body : Code) (i : Nat) :
    Lane := ⟨a,a.task.args p,body,p.heap,a.out p steps st,i⟩

def Mode.origin (a : Mode) (p : Dense.Layout) := match a.task with
  | .setup => p.pk
  | .enc | .companion => p.ct
  | .key => p.sample

def Mode.stride (a : Mode) :=
  if a.task = .key then (if a.wide then 471424 else 55912) else 256*a.L

def Mode.destinationPort (a : Mode) :=
  if a.task = .key then keyPort a.wide else a.mix.port

def Mode.primary (a : Mode) (p : Dense.Layout) : PEArray :=
  ⟨a.origin p+a.destinationPort.off,a.stride,8*a.destinationPort.count,a.n⟩

def Mode.pointer (a : Mode) (p : Dense.Layout) (i : Nat) := a.origin p+i*a.stride
def Mode.dest (a : Mode) (p : Dense.Layout) (i : Nat) := a.pointer p i+a.destinationPort.off

theorem Mode.member (a : Mode) (p : Dense.Layout) (steps : Nat) (st : Stage) :
    a.primary p ∈ a.out p steps st := by
  rcases a with ⟨t,b⟩
  cases t <;> cases b <;>
    simp [primary,out,Dense.targets,peArrays,Dense.destination,Task.op,shape,
      denseArray,Dense.ctInit,Dense.anchor,Dense.poly,Dense.row,origin,destinationPort,
      keyPort,Mix.port,mix,stride,n,L,rows,Nat.add_assoc]

theorem Mode.width (a : Mode) :
    0 < a.destinationPort.count ∧ 8*a.destinationPort.count ≤ a.stride ∧
      a.stride < 2^31 ∧ a.stride%8 = 0 ∧ a.destinationPort.off%8 = 0 := by
  rcases a with ⟨t,b⟩; cases t <;> cases b <;> decide

theorem Mode.ordered {a : Mode} {i j : Nat} (p : Dense.Layout) (h : i < j) :
    a.dest p i+8*a.destinationPort.count ≤ a.dest p j := by
  have := Nat.mul_le_mul_right a.stride (show i+1 ≤ j from h)
  rw [Nat.succ_mul] at this
  have := a.width.2.1
  unfold dest pointer
  omega

variable {a : Mode} {p : Dense.Layout} {st : Stage} {steps i : Nat} {body : Code}

theorem Mode.limit (room : Dense.Room p (a.shape steps) st a.task.op a.n)
    (hi : i < a.n) : a.dest p i+8*a.destinationPort.count ≤ B := by
  have end' := room.1 _ (a.member p steps st)
  have ord := Mode.ordered (a := a) p hi
  simp only [PEArray.limit,primary] at end'
  unfold dest pointer at *
  omega

theorem Mode.slot (room : Dense.Room p (a.shape steps) st a.task.op a.n)
    (hi : i < a.n) (al : a.origin p % 8 = 0)
    (bytes : CoveredBytes p.heap (a.dest p i) (8*a.destinationPort.count)) :
    Slot (a.lane p steps st body i) (a.dest p i) a.destinationPort.count := by
  obtain ⟨_,_,_,stride,off⟩ := a.width
  refine ⟨bytes,?_,a.limit room hi,?_⟩
  · simp [dest,pointer,Nat.add_mod,Nat.mul_mod,stride,off,al]
  · intro y lo up
    change Dense.ownsByte (a.out p steps st) a.n i y = true
    simp only [Dense.ownsByte,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    refine ⟨hi,_,a.member p steps st,hi,?_,?_⟩
    all_goals simp only [primary] at *; unfold dest pointer at lo up; omega

theorem Mode.noOverlap {u v : Nat} (h : u ≠ v) (p : Dense.Layout) (x : Nat)
    (hu : a.dest p u ≤ x ∧ x < a.dest p u+8*a.destinationPort.count)
    (hv : a.dest p v ≤ x ∧ x < a.dest p v+8*a.destinationPort.count) : False := by
  rcases Nat.lt_or_gt_of_ne h with hu'|hv'
  · have := Mode.ordered (a := a) p hu'; omega
  · have := Mode.ordered (a := a) p hv'; omega

theorem Mode.disjoint (hs : steps = 1 ∨ steps = 2)
    (room : Dense.Room p (a.shape steps) st a.task.op a.n) :
    PEAllocation Dense.world (a.out p steps st) := dense_allocated (a.dense hs) room

end ExpLUT.InitPTX

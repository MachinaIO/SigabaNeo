import ExpLUT.FlowSections
import ExpLUT.FlowFactorSpec

/-! The precise dense factor launch, scratch footprint and invariants for each live lane. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

def factorName (u : Bool) :=
  "_ZN6explut2pe7executeINS0_2PEILi" ++ (if u then "7ELi126EE" else "4ELi24EE") ++
  "8peFactorEEEvT_i"

def factorDepot (u : Bool) := if u then "__local_depot21" else "__local_depot7"

def factorKernel (u : Bool) (body : Code) : KDecoded :=
  { body, sregs := [.ntid .x,.ctaid .x,.tid .x],
    V := ⟨[⟨factorName u ++ "_param_0", .param, 262144, 8, 8, []⟩,
           ⟨factorName u ++ "_param_1", .param, 524288, 4, 4, []⟩,
           ⟨factorDepot u, .local, 786432, 384, 16, []⟩]⟩,
    ext := none, dirs := [], peers := false, paired := false, warned := {uni := 62} }

def factorOut (u : Bool) (base : Nat) :=
  [denseArray (base+ftraps u) (48*frect u) 16,
   denseArray (base+flower u) (48*fsquare u) 16,
   denseArray (base+fstatus u) 1 16]

def factorShape (u : Bool) (steps : Nat) : Shape :=
  ⟨if u then 7 else 4,frows u,steps⟩

theorem factor_targets (u : Bool) (p : Dense.Layout) (steps : Nat) (st : Stage) :
    Dense.targets p (factorShape u steps) st .factor 16 = factorOut u p.sample := by
  cases u <;> simp [Dense.targets,peArrays,Dense.destination,Dense.trapBase,Dense.status,
    factorShape,frows,factorOut,ftraps,flower,fstatus,frect,fsquare,Dense.inputSize,
    Dense.offlineSize,Dense.drawSize,Nat.add_assoc]

structure FactorJob where
  wide : Bool
  base : Nat
  body : Code
  heap : Heap
  fuel : Nat

def FactorJob.batch (s : FactorJob) : Batch :=
  ⟨factorKernel s.wide s.body,[s.base,16],1,32,List.range 32,s.fuel⟩

def FactorJob.env (s : FactorJob) := s.batch.env s.heap
def FactorJob.init (s : FactorJob) := s.batch.init s.heap
def FactorJob.out (s : FactorJob) := factorOut s.wide s.base
def FactorJob.writes (s : FactorJob) (i k j : Nat) :=
  Dense.ownsByte s.out 16 i (absAddr s.heap k j)
def FactorJob.reads (s : FactorJob) (i k j : Nat) :=
  Dense.readsByte s.out 16 i (absAddr s.heap k j)
def FactorJob.accept (s : FactorJob) (i : Nat) :=
  Dense.checkEvent s.heap 32 i (s.writes i) (s.reads i)
def FactorJob.localAt (s : FactorJob) (i j : Nat) :=
  Loc.byte (factorDepot s.wide) (privatePlace 32 i) j

/-- No assumptions on the value of a trap, a matrix entry or a status flag. -/
structure FactorJob.Layout (s : FactorJob) : Prop where
  align : s.base % 8 = 0
  room : s.base + fstatus s.wide + 16 ≤ 2^64
  mapped : CoveredBytes s.heap s.base (fstatus s.wide+16)

structure FactorJob.Memory (s : FactorJob) (m : Bytes) : Prop where
  fresh : Fresh m
  global : ∀ j < fstatus s.wide+16, available s.init m (cell s.heap (s.base+j))

structure FactorJob.At (s : FactorJob) (i w : Nat) (m : Bytes) : Prop extends s.Memory m where
  locals : ∀ j, populated w j → available s.init m (s.localAt i j)

theorem FactorJob.Memory.next {s : FactorJob} {m n : Bytes}
    (ok : s.Memory m) (grow : Preserves m n) : s.Memory n :=
  ⟨grow.fresh ok.fresh,fun j hj => grow.keeps _ _ (ok.global j hj)⟩

def FactorJob.Lane (s : FactorJob) (h : s.Layout) (i : Nat) (hi : i < 16) : Factor :=
  ⟨s.wide,s.base,i,h.align,h.room,hi⟩

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_targets
#print axioms Flow.FactorJob.Memory.next
end ExpLUT

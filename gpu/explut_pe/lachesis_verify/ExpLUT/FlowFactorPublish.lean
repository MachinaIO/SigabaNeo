import ExpLUT.FlowFactorGrid
import ExpLUT.FlowGlobal
import ExpLUT.FlowFactorReady

/-! A production PE factor job from the actual launch packet through concurrent publication. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

variable {u : Bool} {p : Dense.Plan} {m : Bytes} {steps : Nat} {st : Stage}

/-- The exposed precondition describes initialized memory, alignment and
the normal launch limits. It does not assume successful replay. -/
structure FactorInput (u : Bool) (p : Dense.Plan) (m : Bytes) : Prop where
  heaps : heapOK p.heap
  fresh : Fresh m
  align : p.sample%8 = 0
  room : p.sample + fstatus u + 16 ≤ 2^64
  cells : ∀ j < fstatus u + 16, (snapshot p.heap m (p.sample+j)).isSome
  budget : 2400000011 ≤ p.fuel

theorem factor_input (hp : FactorInput u p m) :
    (factorInstance u p).Layout ∧ (factorInstance u p).Memory m := by
  have hw (j : Nat) (hj : j < fstatus u+16) :=
    represented (factorInstance u p).batch (hp.cells j hj)
  exact ⟨⟨hp.align,hp.room,fun _ h => (hw _ h).1⟩,
    hp.fresh,fun _ h => (hw _ h).2⟩

theorem factor_job (code : factorReady u (p.kernel .factor))
    (input : FactorInput u p m) (steps : Nat) (st : Stage) :
    let s := factorInstance u p
    Checked.job p (factorShape u steps) m (st,.grid .factor 16) =
      Checked.grid s.batch p.heap s.out 16 m := by
  let s := factorInstance u p
  have point : Dense.packet p.toLayout (factorShape u steps) st m .factor = some (.factor,[p.sample]) := rfl
  have batch : Dense.batch p .factor [p.sample] 16 = s.batch := by
    rw [Dense.batch,(factor_kernel code).1]
    rfl
  have check : Checked.roomOK p.toLayout (factorShape u steps) st .factor 16 := by
    simp only [Checked.roomOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    exact ⟨(factor_room (p := p.toLayout) (steps := steps)
      (st := st) (u := u) input.room).1,True.intro⟩
  have admitted : s.batch.accepted p.heap := factor_accepted (factor_input (u := u) (p:=p) input).1 input.heaps
  have arg : [p.sample].all (· < B) := by
    simp [B]
    have := input.room
    omega
  simp only [Checked.job,point,Option.bind_eq_bind,Option.bind_some,batch,admitted,check,arg,
    Bool.and_self,factor_targets]
  rfl

structure FactorJob.Published (s : FactorJob) (m v : Bytes) : Prop where
  accepted : s.batch.accepted s.heap
  checked : Checked.grid s.batch s.heap s.out 16 m = some v
  replay : Replay.serial s.batch s.heap s.batch.order m = .ok v
  concurrent : ∃ pol, LachesisReplayLink.Result s.batch s.heap pol m v
  fresh : Fresh v
  keeps : ∀ x, (snapshot s.heap m x).isSome → (snapshot s.heap v x).isSome
  outside : ∀ x, (∀ i < 16, ¬ Dense.ownsByte s.out 16 i x) →
    stored s.heap v x = stored s.heap m x ∧ snapshot s.heap v x = snapshot s.heap m x

/-- Factor launch success, reorderability and frame, with all active PCs,
the full private depot and all inactive lanes checked on the same heap. -/
theorem dense_factor (code : factorReady u (p.kernel .factor)) (input : FactorInput u p m)
    (depth : steps = 1 ∨ steps = 2) (st : Stage) :
    ∃ v, Checked.job p (factorShape u steps) m (st,.grid .factor 16) = some v ∧
      (factorInstance u p).Published m v := by
  let s := factorInstance u p
  obtain ⟨lay,mem⟩ := factor_input (u := u) (p:=p) input
  have cert : s.cert := (factor_kernel code).2
  obtain ⟨v,run⟩ := factor_grid lay mem cert input.budget
  have eq : Checked.grid s.batch s.heap (Dense.targets p.toLayout (factorShape u steps) st .factor 16)
      16 m = some v := by rw [factor_targets]; exact run
  have profile : (factorShape u steps).dense := by
    refine ⟨?_,depth⟩
    cases u <;> simp [factorShape,frows]
  obtain ⟨exec,pub⟩ := checked_grid (b:=s.batch) (p:=p.toLayout) (op:=.factor)
    (count:=16) (st:=st) profile (factor_room (p := p.toLayout) (steps := steps)
      (st := st) (u := u) input.room) List.nodup_range eq
  obtain ⟨fresh,stay,ext⟩ := checked_global run
  rw [factor_job (u:=u) (p:=p) code input]
  exact ⟨v,run,factor_accepted lay input.heaps,run,exec,pub,fresh,stay,ext⟩

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_input
#print axioms Flow.factor_job
#print axioms Flow.dense_factor
end ExpLUT

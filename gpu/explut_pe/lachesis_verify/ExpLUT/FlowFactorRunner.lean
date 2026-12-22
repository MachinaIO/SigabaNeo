import ExpLUT.FlowFactorArgs
import ExpLUT.FlowFactorReads
import ExpLUT.FlowFactorWrites
import ExpLUT.FlowFactorControl

/-! Instantiate the projected program with the checked byte interpreter and physical thread IDs. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

variable {s : FactorJob} {i a k n w w' : Nat} {m : Bytes}

def FactorJob.port (s : FactorJob) (L : s.Layout) (i : Nat) :=
  if hi : i < 16 then (s.Lane L i hi).port
  else (s.Lane L 0 (by decide)).inactive

theorem factor_safe (L : s.Layout) (hi : i < 32) (hb : 2400000011 ≤ s.fuel) :
    Safe (factorGraph s.wide) (s.port L i) 0 (laneFile i) 0 s.fuel := by
  unfold FactorJob.port
  split
  next active => exact factor_control (s.Lane L i active) _ hb
  next inactive => exact factor_inactive (s.Lane L 0 (by decide)) i _ (by omega) hi (by omega)

def FactorJob.runner (s : FactorJob) (L : s.Layout) (i : Nat) (p : Plan)
    (valid : p.check) (code : p.code = s.body)
    (proj : (factorGraph s.wide).check p) :
    Runner (factorGraph s.wide) (s.port L i) where
  e := s.env i
  init := s.init
  accept := s.accept i
  plan := p
  valid := valid
  code := code.symm
  proj := proj
  inv := s.At i
  stop := by simp [Accepts,done,FactorJob.accept,Dense.checkEvent]
  arg inv eq := by
    refine factor_args L inv.fresh ?_
    unfold FactorJob.port at eq
    split at eq <;> exact eq
  read inv req := by
    unfold FactorJob.port at req
    split at req
    next active => exact factor_reads (L := L) (hi := active) inv req
    · exact False.elim req
  write inv req := by
    unfold FactorJob.port at req
    split at req
    next active => exact factor_writes (L := L) (hi := active) inv req
    · exact False.elim req

theorem factor_first (s : FactorJob) {p : Plan} (valid : p.check)
    (ok : initialOK s.batch.kernel p) (i : Nat) :
    Live p (({pc := (s.env i).entry} : Replay.Frame).view (s.env i)) := by
  have he (e : E) : ({pc := e.entry} : Replay.Frame).view e = e.start := by
    simp [Replay.Frame.view,Env.start]
  rw [he]
  exact first valid ok (s.batch.launch s.heap) _ _

theorem factor_registers (s : FactorJob) (hi : i < 32) :
    Agrees factorTrack (laneFile i)
      (({pc := (s.env i).entry} : Replay.Frame).view (s.env i)) := by
  intro d _ v hv
  have hx : i / 32 = 0 := Nat.div_eq_of_lt hi
  have hy : i % 32 = i := Nat.mod_eq_of_lt hi
  simp only [Replay.Frame.view,Std.HashMap.getElem?_empty] at hv
  change ((s.batch.launch s.heap).env (factorKernel s.wide s.body) (i/32) (i%32)).initial d =
    some v at hv
  rw [hx,hy] at hv
  match d with
  | 0 | 1 => exact Option.some.inj hv
  | 2 =>
    simp [FactorJob.batch,Batch.launch,KLaunch.env,threadEnv,factorKernel,sregOf,coord,pos,hy] at hv
    exact hv
  | d+3 =>
    simp [KLaunch.env,threadEnv,factorKernel] at hv

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_safe
#print axioms Flow.factor_first
#print axioms Flow.factor_registers
end ExpLUT

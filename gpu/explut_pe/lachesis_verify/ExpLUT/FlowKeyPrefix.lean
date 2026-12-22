import ExpLUT.FlowFactorPublish
import ExpLUT.InitRingExact

/-! Connect factor publication and the host status test to both replay semantics. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink InitPTX InitPTX.Verify InitPTX.Ring InitPTX.Ring.Fixtures

variable {u : Bool} {p : Dense.Plan} {m v : Bytes} {steps : Nat}

theorem factor_prefix (code : factorReady u (p.kernel .factor))
    (hp : FactorInput u p m) (st : Stage) (steps : Nat)
    (pub : (factorInstance u p).Published m v) :
    Prefix p (factorShape u steps) [(st,.grid .factor 16)] m v := by
  let s := factorInstance u p
  let b := Dense.batch p .factor [p.sample] 16
  have pkt : Dense.packet p.toLayout (factorShape u steps) st m .factor =
      some (.factor,[p.sample]) := rfl
  have eq : b = s.batch := by unfold b; rw [Dense.batch,(factor_kernel code).1];rfl
  have ok : b.accepted p.heap := by rw [eq]; exact pub.accepted
  have ser : Replay.serial b p.heap b.order m = .ok v := by rw [eq]; exact pub.replay
  have link : ∃ policy, LachesisReplayLink.Result b p.heap policy m v := by
    rw [eq];exact pub.concurrent
  have checked : Checked.job p (factorShape u steps) m (st,.grid .factor 16) = some v := by
    rw [factor_job code hp]; exact pub.checked
  have plain : Dense.stepJob p (factorShape u steps) m (st,.grid .factor 16) = some v := by
    have eb : Dense.batch p .factor [p.sample] 16 = b := rfl
    have arg : [p.sample].all (· < B) := by simp [B]; have := hp.room; omega
    simp only [Dense.stepJob,pkt,Option.bind_eq_bind,Option.bind_some,eb,arg,ok,Bool.and_self]
    change (Replay.serial b p.heap b.order m).toOption = some v
    rw [ser]; rfl
  constructor
  intro tail z after
  refine ⟨?_,?_,.gpu pkt (replay_admits ok) (replay_publish ser) link after.safe⟩
  · simpa [checked] using after.checked
  · simpa [plain] using after.plain

theorem factor_checked_status {s : Shape} :
    Dense.host p.toLayout s v .checkFactor = some v ↔
      ∀ i < 16, stored p.heap v (Dense.status p.toLayout s+i) = some 1 := by
  simp [Dense.host,Dense.allSet,List.all_eq_true]

theorem factor_halt {s : Shape} (tail : List Dense.Job)
    (bad : ∃ i < 16, stored p.heap v (Dense.status p.toLayout s+i) ≠ some 1) :
    (((.keyGen,.host .checkFactor)::tail).foldlM (Checked.job p s) v : Option Bytes) = none ∧
    (((.keyGen,.host .checkFactor)::tail).foldlM (Dense.stepJob p s) v : Option Bytes) = none := by
  have no : ¬ Dense.allSet p.toLayout v (Dense.status p.toLayout s) 16 := by
    obtain ⟨i,hi,err⟩ := bad
    exact fun pass => err (dense_status pass i hi)
  simp [Checked.job,Dense.stepJob,Dense.host,no]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_prefix
#print axioms Flow.factor_checked_status
#print axioms Flow.factor_halt
end ExpLUT

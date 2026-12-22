import ExpLUT.FlowKeyTargets
import ExpLUT.FlowKeyPrefix
import ExpLUT.IRSchedule

/-! Locate the fused target operation inside the emitted PEIR file and stop before any suffix on failed status. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink InitPTX InitPTX.Verify InitPTX.Ring InitPTX.Ring.Fixtures

variable {u : Bool} {p : Dense.Plan} {m v : Bytes} {steps : Nat}

def targetsIR (s : Shape) : List Dense.Job :=
  (irActions s .keyGen .targets).map fun a => (.keyGen,a)

def beforeTargets (s : Shape) := Dense.stageJobs s .setup ++
  ((List.range s.steps).flatMap (evalStep (3*s.limbs) false) ++ [Action.host .keyPrepare]).map
    (Stage.keyGen,·)

def afterTargets (s : Shape) :=
  [(Stage.keyGen, Action.grid .sample 4),(.keyGen,.host .checkSample)] ++
  Dense.stageJobs s .enc ++
  (([Action.host .initCT] ++ (List.range s.steps).flatMap (evalStep (3*s.limbs) true)) ++
    [Action.grid .dec 4]).map (Stage.dec,·)

theorem targets_position (s : Shape) {src : String} (ok : ExpLUTIR.supported src) :
    irPlan s src = some (beforeTargets s ++ targetsIR s ++ afterTargets s) := by
  rw [ir_plan s ok]
  simp [Dense.beforeDecode,beforeTargets,targetsIR,afterTargets,Dense.stageJobs,irActions,
    graph,List.append_assoc]

theorem targets_artifact (s : Shape) :
    irPlan s ExpLUTIR.source = some (beforeTargets s ++ targetsIR s ++ afterTargets s) :=
  targets_position s ExpLUTIR.source_supported

def goodFlags (p : Dense.Plan) (s : Shape) (v : Bytes) :=
  ∀ i < 16, stored p.heap v (Dense.status p.toLayout s+i) = some 1

def failedAtFlags (p : Dense.Plan) (s : Shape) (m v : Bytes) :=
  (∃ i < 16, stored p.heap v (Dense.status p.toLayout s+i) ≠ some 1) ∧
    ∀ tail : List Dense.Job,
      (targetsIR s ++ tail).foldlM (Checked.job p s) m = none ∧
      (targetsIR s ++ tail).foldlM (Dense.stepJob p s) m = none

theorem targets_stopped {s : Shape} (prefixRun : Prefix p s [(.keyGen,.grid .factor 16)] m v)
    (neg : ¬goodFlags p s v) : failedAtFlags p s m v := by
  unfold goodFlags at neg
  push Not at neg
  refine ⟨neg,?_⟩
  intro tail
  have eq : targetsIR s ++ tail =
      [(.keyGen,.grid .factor 16)] ++
      ((.keyGen,.host .checkFactor)::(.keyGen,.grid .keyGen 4)::tail) := rfl
  have bad := factor_halt ((.keyGen,.grid .keyGen 4)::tail) neg
  rw [eq]
  simp only [List.foldlM_append,prefixRun.close.checked,prefixRun.close.plain,
    Option.bind_eq_bind,Option.bind_some]
  exact bad

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.targets_position
#print axioms Flow.targets_artifact
#print axioms Flow.targets_stopped
end ExpLUT

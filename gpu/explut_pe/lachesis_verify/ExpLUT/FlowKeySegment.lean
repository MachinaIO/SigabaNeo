import ExpLUT.FlowKeyLower

/-! Full factor-to-KeyGen dispatch for the PEIR targets operation, with explicit host abort and suffix semantics. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink InitPTX InitPTX.Verify InitPTX.Ring InitPTX.Ring.Fixtures

variable {u : Bool} {p : Dense.Plan} {m v : Bytes} {steps : Nat}

structure Issued (u : Bool) (p : Dense.Plan) (steps : Nat) (m v z : Bytes) : Prop where
  flags : goodFlags p (factorShape u steps) v
  run : Prefix p (factorShape u steps) (targetsIR (factorShape u steps)) m z
  target : (targetLaunch u p steps v).Published v z
  exact : FiniteKeyTarget (targetLaunch u p steps v) z
  writes : stored p.heap z = (targetLaunch u p steps v).paint (stored p.heap v)
  snapshot : Replay.snapshot p.heap z =
    (targetLaunch u p steps v).paint (Replay.snapshot p.heap v)

/-- Every initial condition is checked on the entry state. The first
bad factor flag prevents the target launch and the entire continuation.
If the flags pass, the four projected ring targets are determined. -/
theorem targets (code : TargetCode u p) (inp : TargetInput u p steps m) :
    ∃ v, (factorInstance u p).Published m v ∧
      Prefix p (factorShape u steps) [(.keyGen,.grid .factor 16)] m v ∧
      (failedAtFlags p (factorShape u steps) m v ∨ ∃ z, Issued u p steps m v z) := by
  obtain ⟨v,_,pub⟩ := dense_factor code.prep inp.factor inp.init.steps_ok .keyGen
  have before := factor_prefix code.prep inp.factor .keyGen steps pub
  refine ⟨v,pub,before,?_⟩
  by_cases pass : goodFlags p (factorShape u steps) v
  · right
    have next : Prefix p (factorShape u steps) [(.keyGen,.host .checkFactor)] v v :=
      Verify.host ((factor_checked_status (s:=factorShape u steps) (p:=p) (v:=v)).2 pass)
    have stable := factor_keeps inp.away pub
    have ready := key_after pub stable inp.init
    have fed := preserved_targets stable inp.init.steps_ok inp.values
    obtain ⟨z,_,output,exactRing,stores,image⟩ :=
      finite_key (st:=.keyGen) code.control code.ring
        (Nat.le_trans (budget_key u) inp.factor.budget) ready fed
    have done := prefix_of_published (st:=.keyGen) code.control ready output
    exact ⟨z,pass,(before.trans next).trans done,output,exactRing,stores,image⟩
  · exact Or.inl (targets_stopped before pass)

theorem targets_continue {z : Bytes} (ok : Issued u p steps m v z)
    (tail : List Dense.Job) (n : Bytes)
    (endRun : SegmentRun p (factorShape u steps) tail z n) :
    SegmentRun p (factorShape u steps)
      (targetsIR (factorShape u steps) ++ tail) m n := ok.run.extend endRun

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.targets
#print axioms Flow.targets_continue
end ExpLUT

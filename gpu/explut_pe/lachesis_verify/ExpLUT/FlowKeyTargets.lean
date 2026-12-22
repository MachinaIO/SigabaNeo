import ExpLUT.FlowKeyTree

/-! Derive post-factorization ring premises from initial words, for both key shapes. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink InitPTX InitPTX.Verify InitPTX.Ring InitPTX.Ring.Fixtures

variable {u : Bool} {p : Dense.Plan} {m v : Bytes} {steps : Nat}

abbrev targetLaunch (u : Bool) (p : Dense.Plan) (steps : Nat) (m : Bytes) :=
  actual (keyMode u) p steps .keyGen m

theorem target_fields {i : Nat} {a : InitPTX.Ring.Target}
    (mem : a ∈ Formula.fields ((targetLaunch u p steps m).cfg i)) :
    a = Formula.first ((targetLaunch u p steps m).cfg i) := List.mem_singleton.mp mem

theorem target_support {i : Nat} {a : InitPTX.Ring.Target} (hi : i < 4) (hs : steps = 1 ∨ steps = 2)
    (mem : a ∈ Formula.fields ((targetLaunch u p steps m).cfg i)) :
    KSupport u (keyMode u).L a.count a.expr := by
  obtain rfl := target_fields (p:=p) (u:=u) (steps:=steps) (m:=m) mem
  let g := targetLaunch u p steps m
  have len : (g.cfg i).steps = steps :=
    (ranks (a := keyMode u) (p := g.args) i hs).2.2 rfl
  unfold Formula.first Formula.principal
  dsimp only
  rw [show ((targetLaunch u p steps m).cfg i).steps = steps from len]
  exact KSupport.key u hi hs

theorem preserved_targets (hold : Held u (KeyWords p m) (KeyWords p v))
    (hs : steps = 1 ∨ steps = 2)
    (pre : Cells (targetLaunch u p steps m)) :
    Cells (targetLaunch u p steps v) := by
  refine ⟨hold.encoding pre.toEncoded,?_⟩
  intro i hi a ha
  exact hold.transfer (target_support (u:=u) (steps:=steps) (p:=p) (m:=v) hi hs ha) (pre.operands i hi a ha)

theorem budget_key (u : Bool) : ceiling (keyMode u) ≤ 2400000011 := by
  cases u <;> decide

/-- Static checks and the bytes at entry to the fused factor/target
subprogram determine all conditions on its target-writing launch. -/
structure TargetInput (u : Bool) (p : Dense.Plan) (steps : Nat) (m : Bytes) : Prop where
  factor : FactorInput u p m
  away : Away u p
  init : Input (keyMode u) p.toLayout steps m
  values : Cells (targetLaunch u p steps m)

structure TargetCode (u : Bool) (p : Dense.Plan) : Prop where
  prep : factorReady u (p.kernel .factor)
  control : codeReady (keyMode u) (p.kernel .keyGen)
  ring : Formula.verify (keyMode u) (p.kernel .keyGen).body.toArray

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.target_fields
#print axioms Flow.target_support
#print axioms Flow.preserved_targets
#print axioms Flow.budget_key
end ExpLUT

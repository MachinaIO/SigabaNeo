import ExpLUT.InitBytes
import ExpLUT.InitShape

/-! End-to-end dense jobs. The only code condition is a static predicate
on the decoded entry. It does not take the heap, pointers, coefficients
or any execution results. All allocated lanes are executed, including
the inactive tail, and both views of memory are accounted for. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify


def codeReady (a : Mode) (d : KDecoded) :=
  audit a d && slices a d.body && validCode a d.body.toArray

namespace Launch

structure Published (g : Launch) (m u : Bytes) : Prop where
  admitted : g.batch.accepted g.p.heap
  checked : Checked.grid g.batch g.p.heap g.out g.a.n m = some u
  replay : Replay.serial g.batch g.p.heap g.batch.order m = .ok u
  publication : ∃ policy, LachesisReplayLink.Result g.batch g.p.heap policy m u
  fresh : Fresh u
  outside : ∀ x, (∀ i < g.a.n, ¬g.owns i x) →
    stored g.p.heap u x = stored g.p.heap m x ∧ snapshot g.p.heap u x = snapshot g.p.heap m x
  outputs : ∀ i < g.a.n, g.Target i u

theorem inside {g : Launch} {i : Nat} (hi : i < g.a.n) : i ∈ g.batch.order := by
  change i ∈ List.range ((g.a.n+31)/32*32)
  rw [List.mem_range]; omega

theorem publish {g : Launch} {m : Bytes}
    (h : g.Static) (heaps : heapOK g.p.heap) (fresh : Fresh m)
    (inputs : ∀ i < g.a.n, g.ready i m) : ∃ u, g.Published m u := by
  have nd : g.batch.order.Nodup := List.nodup_range
  have range : ∀ i ∈ g.batch.order, i < g.batch.grid*g.batch.dim :=
    fun _ hi => List.mem_range.mp hi
  obtain ⟨u,pass,result⟩ := h.fold fresh nd range (fun i _ => inputs i)
  have eq : Checked.grid g.batch g.p.heap (Dense.targets g.p (g.a.shape g.steps)
      g.stage g.a.task.op g.a.n) g.a.n m = some u := pass
  obtain ⟨replay,pub⟩ := checked_grid (g.a.dense h.steps) h.room nd eq
  refine ⟨u,admitted g.a h.spaces.fits heaps,eq,replay,pub,result.fresh,?_,?_⟩
  · intro x ext
    apply result.outer
    intro i _ own
    have lt := of_decide_eq_true (Bool.and_eq_true_iff.mp own).1
    exact ext i lt own
  exact fun i hi => result.slots i (inside hi) hi

end Launch

def actual (a : Mode) (p : Dense.Plan) (steps : Nat) (st : Stage) (m : Bytes) : Launch :=
  instanceOf a p.toLayout steps st (p.kernel a.task.kind).body p.fuel m

theorem dense_init {a : Mode} {p : Dense.Plan} {steps : Nat} {st : Stage} {m : Bytes}
    (code : codeReady a (p.kernel a.task.kind)) (budget : ceiling a ≤ p.fuel)
    (inputs : Input a p.toLayout steps m) :
    ∃ u, Checked.job p (a.shape steps) m (st,.grid a.task.op a.n) = some u ∧
      (actual a p steps st m).Published m u := by
  simp only [codeReady,Bool.and_eq_true] at code
  obtain ⟨ker,tmpl,_⟩ := audit_ok code.1.1
  have h : (actual a p steps st m).Static :=
    ⟨inputs.steps_ok,tmpl.guard,code.2,budget,inputs.spaces,inputs.valuation⟩
  obtain ⟨u,pub⟩ := Launch.publish h inputs.heaps inputs.fresh
    (fun i hi => inputs.ready (st := st) (body := (p.kernel a.task.kind).body)
      (fuel := p.fuel) hi)
  refine ⟨u,?_,pub⟩
  have room : Dense.Room p.toLayout (a.shape steps) st a.task.op a.n := h.room
  rw [job ker inputs.heaps inputs.spaces.fits room]
  exact pub.checked

end Verify
end ExpLUT.InitPTX

namespace ExpLUT
open InitPTX InitPTX.Verify LachesisReplayLink Replay

theorem dense_setup {b : Bool} {p : Dense.Plan} {steps : Nat} {st : Stage} {m : Bytes}
    (code : codeReady ⟨.setup,b⟩ (p.kernel .setup))
    (budget : ceiling ⟨.setup,b⟩ ≤ p.fuel)
    (inputs : Input ⟨.setup,b⟩ p.toLayout steps m) :
    let a : Mode := ⟨.setup,b⟩
    ∃ u, Checked.job p (a.shape steps) m (st,.grid .setup a.n) = some u ∧
      (actual a p steps st m).Published m u :=
  dense_init (a := ⟨.setup,b⟩) (st := st) code budget inputs

theorem dense_companion {b : Bool} {p : Dense.Plan} {steps : Nat} {st : Stage} {m : Bytes}
    (code : codeReady ⟨.companion,b⟩ (p.kernel .companion))
    (budget : ceiling ⟨.companion,b⟩ ≤ p.fuel)
    (inputs : Input ⟨.companion,b⟩ p.toLayout steps m) :
    let a : Mode := ⟨.companion,b⟩
    ∃ u, Checked.job p (a.shape steps) m (st,.grid .companion a.n) = some u ∧
      (actual a p steps st m).Published m u :=
  dense_init (a := ⟨.companion,b⟩) (st := st) code budget inputs

theorem dense_enc {b : Bool} {p : Dense.Plan} {steps : Nat} {st : Stage} {m : Bytes}
    (code : codeReady ⟨.enc,b⟩ (p.kernel .enc))
    (budget : ceiling ⟨.enc,b⟩ ≤ p.fuel)
    (inputs : Input ⟨.enc,b⟩ p.toLayout steps m) :
    let a : Mode := ⟨.enc,b⟩
    ∃ u, Checked.job p (a.shape steps) m (st,.grid .enc a.n) = some u ∧
      (actual a p steps st m).Published m u :=
  dense_init (a := ⟨.enc,b⟩) (st := st) code budget inputs

theorem dense_keyGen {b : Bool} {p : Dense.Plan} {steps : Nat} {st : Stage} {m : Bytes}
    (code : codeReady ⟨.key,b⟩ (p.kernel .keyGen))
    (budget : ceiling ⟨.key,b⟩ ≤ p.fuel)
    (inputs : Input ⟨.key,b⟩ p.toLayout steps m) :
    let a : Mode := ⟨.key,b⟩
    ∃ u, Checked.job p (a.shape steps) m (st,.grid .keyGen a.n) = some u ∧
      (actual a p steps st m).Published m u :=
  dense_init (a := ⟨.key,b⟩) (st := st) code budget inputs

end ExpLUT

import ExpLUT.InitStage

/-! Compose the four grid proofs with the ordinary dense machine, including
its SafeSteps trace. The local segment rule permits an arbitrary suffix,
without having to rerun or assume any of the four launches. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

structure SegmentRun (p : Dense.Plan) (s : Shape) (js : List Dense.Job) (m u : Bytes) : Prop where
  checked : js.foldlM (Checked.job p s) m = some u
  plain : js.foldlM (Dense.stepJob p s) m = some u
  safe : SafeSteps p s js m u

structure Prefix (p : Dense.Plan) (s : Shape) (js : List Dense.Job) (m u : Bytes) : Prop where
  extend : ∀ {tail v}, SegmentRun p s tail u v → SegmentRun p s (js ++ tail) m v

variable {p : Dense.Plan} {s : Shape} {js ks : List Dense.Job} {m u v : Bytes}
  {a : Mode} {steps : Nat} {st : Stage}

theorem Prefix.close (h : Prefix p s js m u) : SegmentRun p s js m u := by
  simpa using h.extend (tail := []) (v := u) ⟨rfl,rfl,.nil _⟩

theorem Prefix.trans (h : Prefix p s js m u) (k : Prefix p s ks u v) :
    Prefix p s (js ++ ks) m v := by
  constructor
  intro tail w after
  rw [List.append_assoc]
  exact h.extend (k.extend after)

theorem host {op : HostWork} (ok : Dense.host p.toLayout s m op = some u) :
    Prefix p s [(st,.host op)] m u := by
  constructor
  intro tail v after
  refine ⟨?_,?_,.cpu ok after.safe⟩
  · simpa [Checked.job,ok] using after.checked
  · simpa [Dense.stepJob,ok] using after.plain

theorem prefix_of_published (code : codeReady a (p.kernel a.task.kind))
    (inputs : Input a p.toLayout steps m)
    (pub : (actual a p steps st m).Published m u) :
    Prefix p (a.shape steps) [(st,.grid a.task.op a.n)] m u := by
  let ws := (a.task.args p.toLayout).words a.task
  let b := Dense.batch p a.task.kind ws a.n
  have pkt := packet a.task p.toLayout (a.shape steps) st m
  have abi := (audit_ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp code).1).1).1
  have batch : b = (actual a p steps st m).batch := by
    unfold b
    rw [Dense.batch,abi];rfl
  have ok : b.accepted p.heap := batch.symm ▸ pub.admitted
  have ser : Replay.serial b p.heap b.order m = .ok u := by rw [batch];exact pub.replay
  have link : ∃ policy, LachesisReplayLink.Result b p.heap policy m u := by
    rw [batch];exact pub.publication
  have js : Checked.job p (a.shape steps) m (st,.grid a.task.op a.n) = some u := by
    rw [job abi inputs.heaps inputs.spaces.fits (room rfl inputs.spaces)]
    exact pub.checked
  have plain : Dense.stepJob p (a.shape steps) m (st,.grid a.task.op a.n) = some u := by
    have eb : Dense.batch p a.task.kind ((a.task.args p.toLayout).words a.task) a.n = b := rfl
    simp only [Dense.stepJob,pkt,Option.bind_eq_bind,Option.bind_some,eb,
      (Args.bounded inputs.spaces.fits a.task).1,ok,Bool.and_self]
    change (Replay.serial b p.heap b.order m).toOption = some u
    rw [ser];rfl
  constructor
  intro tail v after
  refine ⟨?_,?_,.gpu pkt (replay_admits ok) (replay_publish ser) link after.safe⟩
  · simpa [js] using after.checked
  · simpa [plain] using after.plain


end Verify
end ExpLUT.InitPTX

namespace ExpLUT
open LachesisReplayLink Replay InitPTX InitPTX.Verify

theorem dense_init_steps {a : Mode} {p : Dense.Plan} {steps : Nat} {st : Stage} {m : Bytes}
    (code : codeReady a (p.kernel a.task.kind)) (budget : ceiling a ≤ p.fuel)
    (inputs : Input a p.toLayout steps m) :
    let g := actual a p steps st m
    ∃ u, Prefix p (a.shape steps) [(st,.grid a.task.op a.n)] m u ∧
      g.Published m u ∧ g.Complete u ∧
      stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,_,pub,rest⟩ := dense_init_numeric (st := st) code budget inputs
  exact ⟨u,prefix_of_published code inputs pub,pub,rest⟩

theorem dense_setup_steps {b : Bool} {p : Dense.Plan} {steps : Nat} {m : Bytes}
    (code : codeReady ⟨.setup,b⟩ (p.kernel .setup))
    (budget : ceiling ⟨.setup,b⟩ ≤ p.fuel)
    (inputs : Input ⟨.setup,b⟩ p.toLayout steps m) :
    let s := (Mode.mk .setup b).shape steps
    let g := actual ⟨.setup,b⟩ p steps .setup m
    ∃ u, Prefix p s (Dense.stageJobs s .setup) m u ∧
      g.Complete u ∧ stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,head,_,body⟩ := dense_init_steps (st := .setup) code budget inputs
  exact ⟨u,Prefix.trans (host (st := .setup) (op := .setupPrepare) rfl)
    (head.trans (host (st := .setup) (op := .setupFinish) rfl)),body⟩

theorem dense_enc_steps {b : Bool} {p : Dense.Plan} {steps : Nat} {m : Bytes}
    (code : codeReady ⟨.enc,b⟩ (p.kernel .enc))
    (next : codeReady ⟨.companion,b⟩ (p.kernel .companion))
    (budget : ceiling ⟨.enc,b⟩ ≤ p.fuel)
    (inputs : Input ⟨.enc,b⟩ p.toLayout steps m)
    (extra : Following b p.toLayout steps m) :
    let s := (Mode.mk .enc b).shape steps
    ∃ v, Prefix p s (Dense.stageJobs s .enc) m v ∧
      stored p.heap v = encImages b p steps (snapshot p.heap m) (stored p.heap m) ∧
      snapshot p.heap v = encImages b p steps (snapshot p.heap m) (snapshot p.heap m) := by
  obtain ⟨u,v,_,pub,comp,pub',_,rest⟩ := dense_enc_stage code next budget inputs extra
  have front := prefix_of_published code inputs pub
  have back := prefix_of_published next (next_input inputs extra pub comp) pub'
  exact ⟨v,Prefix.trans (host (st := .enc) (op := .encPrepare) rfl) (front.trans back),rest⟩

end ExpLUT

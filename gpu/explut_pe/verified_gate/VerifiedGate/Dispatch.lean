import VerifiedGate.Stream
import PE.ExpLUT.Practical.Correctness.Assembly

/-! The four serialized programs, their compiled machines and CUDA pipeline. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.CoinLoader
open SigabaNeo Cslib
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

structure ProgramImage where
  cells : Nat
  code : List Image

def packStage {s : Stage} (a : Gates.Circuit s) : ProgramImage :=
  ⟨a.cells,a.gates.map compileGate⟩

structure Bundle where
  setup : ProgramImage
  key : ProgramImage
  enc : ProgramImage
  dec : ProgramImage

variable {p : Params} {C : Core p}

def bundle (G : Correctness.Gates C) : Bundle :=
  ⟨packStage G.setup,packStage G.key,packStage G.enc,packStage G.dec⟩

def ProgramImage.runM {M : Type → Type} [Monad M] (a : ProgramImage)
    (send : Packet → M Nat) (x c : List Bool) : M (List Bool) :=
  streamM send a.cells a.code x c

/-- The same runner can be used with the Driver API, a simulator, and
the nondeterministic semantics. Each call consumes its own coin slice. -/
def pipeline {M : Type → Type} [Monad M] (send : Packet → M Nat) (B : Bundle)
    (i : _root_.ExpLUT.Inputs) (r : _root_.ExpLUT.Coins) : M _root_.ExpLUT.Transcript := do
  let m ← B.setup.runM send i.setup r.setup
  let k ← B.key.runM send (i.keyGen m) r.keyGen
  let t ← B.enc.runM send (i.enc m) r.enc
  let y ← B.dec.runM send (i.dec m k t) []
  return ⟨m,k,t,y⟩

variable (G : Correctness.Gates C)

def device : _root_.ExpLUT.Device
  | .setup => deviceStage G.setup
  | .keyGen => deviceStage G.key
  | .enc => deviceStage G.enc
  | .dec => deviceStage G.dec

theorem pipeline_iff (a : Address) (i : _root_.ExpLUT.Inputs) (r : _root_.ExpLUT.Coins)
    (z : _root_.ExpLUT.Transcript) :
    pipeline (executeAt a) (bundle G) i r z ↔
      some z = _root_.ExpLUT.execute (device G) i r := by
  change (∃ m, streamM (executeAt a) G.setup.cells (G.setup.gates.map compileGate)
      i.setup r.setup m ∧
    ∃ k, streamM (executeAt a) G.key.cells (G.key.gates.map compileGate)
      (i.keyGen m) r.keyGen k ∧
    ∃ t, streamM (executeAt a) G.enc.cells (G.enc.gates.map compileGate)
      (i.enc m) r.enc t ∧
    ∃ y, streamM (executeAt a) G.dec.cells (G.dec.gates.map compileGate)
      (i.dec m k t) [] y ∧ z = ⟨m,k,t,y⟩) ↔ _
  simp only [stages,exists_eq_left]
  exact Option.some.injEq _ _ |>.symm.to_iff

noncomputable section
variable (w : Core.Wiring) (hw : w.Valid C)
include hw

theorem refines : C.Refines (device G) w (Equiv.refl _) :=
  C.refines_of_stages _ w hw (stage_correct G.setup) (stage_correct G.key)
    (stage_correct G.enc) (fun x hx => stage_correct G.dec x [] hx C.deterministic.symm)

theorem exact_dispatch (tape : List Bool) (ht : tape.length = C.tapeLength) :
    _root_.ExpLUT.execute (device G) w.inputs (C.coins tape) =
      some (Core.record (C.transcript w tape)) := by
  rw [C.dispatch_fixed (device G) w _ (refines G w hw) tape ht]
  congr 3
  exact BitString.ofFn_ofList ht

/-- Pointwise equivalence for actual complete Lachesis executions. The
reverse implication supplies a compatible execution of every launch. -/
theorem exact_execution (a : Address) (tape : List Bool) (ht : tape.length = C.tapeLength)
    (z : _root_.ExpLUT.Transcript) :
    pipeline (executeAt a) (bundle G) w.inputs (C.coins tape) z ↔
      z = Core.record (C.transcript w tape) := by
  rw [pipeline_iff,exact_dispatch G w hw tape ht,Option.some.injEq]

theorem exact_replay (tape ps pk pe pd : List Bool) (ht : tape.length = C.tapeLength)
    (hs : ps.length = C.setup.coinCount + 2 + G.machines.setup.time)
    (hk : pk.length = C.keyGen.coinCount + 2 + G.machines.keyGen.time)
    (he : pe.length = C.enc.coinCount + 2 + G.machines.enc.time)
    (hd : pd.length = C.dec.coinCount + 2 + G.machines.dec.time) :
    (fun t => if t.1 then some (Core.record t.2) else none) <$>
      G.machines.replay w tape ps pk pe pd =
      pure (_root_.ExpLUT.execute (device G) w.inputs (C.coins tape)) := by
  rw [G.machines.joint_fixed w hw tape ps pk pe pd ht hs hk he hd,map_pure,
    exact_dispatch G w hw tape ht]
  rfl

theorem exact_joint :
    C.gpuJoint (device G) w = (G.machines.joint w).map (some ∘ Core.record) ∧
    C.gpuJoint (device G) w = (C.tmJoint w).map (some ∘ Core.record) := by
  rw [G.machines.joint_eq w hw]
  have hj := C.dispatch_tm_joint _ w _ hw (refines G w hw)
  exact ⟨hj,hj⟩

#print axioms pipeline_iff
#print axioms refines
#print axioms exact_execution
#print axioms exact_replay
#print axioms exact_joint
end

end VerifiedGate

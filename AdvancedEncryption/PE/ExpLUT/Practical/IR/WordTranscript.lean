import PE.ExpLUT.Practical.IR.WordGuard

/-! Exact parsed transcript and PMF, and conditional agreement with the policies which omit the public test. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open SpectralSampler Correctness
open Reliability.CalendarTape
variable {P : Profile p} (H : FinitePE.Fits p) (z : Initialized P factors) (m : Template)
  (q : Settings P) (h : Eval.Two p) (init : ℕ → Buffer)

open Reliability.CalendarTape.Call

theorem parsed (ok : Certified q) {src : String} (a : supported src)
    (w : Core.Wiring) (t : List Bool) :
    sourceRun (guarded H z m q) src w t =
      some ((installation H z m q h init).transcript w t) := by
  rw [installation,core_eq h (guarded H z m q) q init ok (mode m) (fun _ => id),source_exact _ a]

theorem law (ok : Certified q) (w : Core.Wiring)
    (hw : w.Valid (installation H z m q h init)) :
    (BitString.uniformList (installation H z m q h init).tapeLength).map
      (sourceRun (guarded H z m q) source w) =
      ((installation H z m q h init).tmJoint w).map some := by
  rw [Core.tmJoint_tape _ w hw,PMF.map_comp]
  rw [funext (parsed H z m q h init ok source_supported w)]
  rfl

/-- Does not require a successful setup. The test is applied to the
actual output of Setup, not to all trapdoors in the ambient type. -/
def eligible (t : List Bool) : Prop :=
  ∀ K T, FinitePE.setup p factors (t.take (setupBits p)) = some (K,T) → q.accepts T = true

theorem onMaster (B : KeyBody p factors) (F : FinitePE.BP p) (x : Attr p) (b : Bool)
    (t : List Bool) (pass : eligible q t) :
    (Correctness.protocol H (Call.restricted (fun T => q.accepts T = true) B)).transcript
      (wiring H F x b) t = (Correctness.protocol H B).transcript (wiring H F x b) t := by
  rw [Call.transcript,Call.transcript]
  let a := (Correctness.protocol H B).coins t
  change reply H F (FinitePE.setup p factors (t.take (setupBits p)))
    (fun K T => Call.onInput (q.accepts T = true) (B.run F K T a.keyGen))
    (fun K => FinitePE.enc factors x b K a.enc) =
    reply H F (FinitePE.setup p factors (t.take (setupBits p)))
    (fun K T => B.run F K T a.keyGen) (fun K => FinitePE.enc factors x b K a.enc)
  cases e : FinitePE.setup p factors (t.take (setupBits p)) with
  | none => rfl
  | some y =>
    obtain ⟨K,T⟩ := y
    simp only [reply,Call.allow (pass K T e)]

theorem unguarded (ok : Certified q) (F : FinitePE.BP p) (x : Attr p) (b : Bool)
    (t : List Bool) (pass : eligible q t) :
    (installation H z m q h init).transcript (wiring H F x b) t =
      (machine (configured H z m.sampling)).transcript (wiring H F x b) t := by
  rw [installed H z m q h init ok,reference]
  exact onMaster H q _ F x b t pass

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR

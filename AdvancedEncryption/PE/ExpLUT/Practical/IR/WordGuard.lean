import PE.ExpLUT.Practical.IR.WordStage
import PE.ExpLUT.Practical.IR.Packed
import PE.ExpLUT.Practical.IR.Source

/-! Encode a guarded physical sampler as a sound finite key body for each supported reservation policy. -/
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

/-- The public sampling policy specifies reservation widths and retries. -/
def body : KeyBody p factors :=
  let D := generated P factors z
  match m with
  | .plain => Correctness.original H P factors D
  | .indexed a n => Correctness.indexed H P D a n
  | .retry a n => Correctness.retried H P D a n

def guarded : Config p := { configured H z m.sampling with allow := q.accepts }

def installation := core h (guarded H z m q) q init

theorem mode : direct m.sampling := by cases m <;> trivial

theorem reference :
    machine (configured H z m.sampling) = Correctness.protocol H (body H z m) := by
  cases m <;> rw [machine_eq] <;> rfl

theorem checked_reference :
    machine (guarded H z m q) =
      Correctness.protocol H (Call.restricted (fun T => q.accepts T = true) (body H z m)) := by
  refine uses_body _ _ ?_ ?_
  · cases m <;> rfl
  intro F K T w
  by_cases ha : q.accepts T = true
  · rw [show (guarded H z m q).allow T = true from ha,ite_eq_left rfl]
    change _ = Call.onInput (q.accepts T = true) _
    rw [Call.allow ha]
    cases m <;> rfl
  · rw [ite_eq_right (show (guarded H z m q).allow T ≠ true from ha)]
    exact (Call.reject ha).symm

theorem installed (ok : Certified q) :
    installation H z m q h init =
      Correctness.protocol H (Call.restricted (fun T => q.accepts T = true) (body H z m)) := by
  rw [installation,core_eq h (guarded H z m q) q init ok (mode m) (fun _ => id),checked_reference]

theorem verified (ok : Certified q) (mar : Safe p) :
    Correctness.Verified H (installation H z m q h init) := by
  rw [installed H z m q h init ok]
  exact Correctness.verify H _ mar

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR

import PE.ExpLUT.Practical.IR.Specialize
import PE.ExpLUT.Practical.Reliability.CalendarFastMachines

/-! The same KeyGen graph drives both packed calendar policies. The checked backend uses the actual integer admission test. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

open Reliability Reliability.CalendarTape

def calendarFFT (g : Bool) (r : ℕ) : Config calendar :=
  let c := calendarConfig (.radix Extension.long 14 r 4)
  if g then { c with allow := ExpLUTSaved.KeyNet.Fast.Guard.allow } else c

theorem uses_body (c : Config p) (body : Correctness.KeyBody p factors)
    (budget : c.sampling.bits p = body.bits)
    (ok : ∀ F K T w, (if c.allow T then selectKey c F K T w else none) = body.run F K T w) :
    machine c = Correctness.protocol c.fit body := by
  rw [machine_eq, specification]
  have eq : (fun (a : (PK p × Trap p) × FinitePE.BP p) w =>
      if c.allow a.1.2 then selectKey c a.2 a.1.1 a.1.2 w else none) =
      (fun a => body.run a.2 a.1.1 a.1.2) := by
    funext a w
    exact ok _ _ _ _
  rw [budget,eq]
  rfl

theorem guarded (r : ℕ) :
    machine (calendarFFT true r) = Call.machine Call.admissible r := by
  refine uses_body (calendarFFT true r) (Call.body Call.admissible r) rfl ?_
  intro F K T w
  rw [← FastMachines.guarded_run r]
  simp only [calendarFFT,calendarConfig,configured,ite_true,selectKey,
    FastMachines.checkedRun,ExpLUTSaved.KeyNet.Fast.Guard.guarded,ExpLUTSaved.KeyNet.Fast.runKey]

theorem fast_eq (g : Bool) (r : ℕ) :
    machine (calendarFFT g r) =
      if g then Call.machine Call.admissible r else RadixTwo.calendarProtocol r := by
  cases g
  · exact radix calendar_fits calendarInitialized Extension.long 14 r 4
  · exact guarded r

theorem fast_machines (g : Bool) (r : ℕ) :
    Correctness.Built calendar_fits (machine (calendarFFT g r)) := by
  rw [fast_eq]
  cases g
  · exact FastMachines.indexed r
  · exact FastMachines.checked r

end
end AdvancedEncryption.ExpLUT.Practical.IR

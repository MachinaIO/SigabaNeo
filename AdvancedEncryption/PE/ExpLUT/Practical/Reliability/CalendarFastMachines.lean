import PE.ExpLUT.Practical.CircuitFastChecks
import PE.ExpLUT.Practical.Reliability.CalendarGuard
import PE.ExpLUT.Practical.Correctness.Family

/-! Four compiled stages for the radix-two profiles. The optional exact admission gate implements the same predicate as the packed checked caller, on every KeyGen input. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace FastMachines
open Correctness RadixTwo ExpLUTSaved ExpLUTSaved.KeyNet.Fast
set_option maxRecDepth 4000

theorem compiled (H : Fits p) {P : SpectralSampler.Profile p} (z : Initialized P factors)
    (d r extra : ℕ) (a : Extension.Profile) (margin : Safe p)
    (hk : Compiled H z d a r extra) :
    Built H (RadixTwo.core d P (generated P factors z) r H a extra) := by
  obtain ⟨c,_,hc⟩ := hk
  exact ⟨_,realize H (RadixTwo.body d P (generated P factors z) r H a extra)
    margin ⟨c,hc⟩⟩

theorem small (r : ℕ) : Built small_fits (smallProtocol r) :=
  compiled small_fits smallInitialized 3 r 4 Extension.short small_safe (smallFast _ _ _)

theorem noisy (r : ℕ) : Built noisy_fits (noisyProtocol r) :=
  compiled noisy_fits noisyInitialized 3 r 4 Extension.short noisy_safe (noisyFast _ _ _)

theorem indexed (r : ℕ) : Built calendar_fits (calendarProtocol r) :=
  compiled calendar_fits calendarInitialized 14 r 4 Extension.long calendar_safe (calendarFast _ _ _)

abbrev checkedRun (r : ℕ) :=
  KeyNet.Fast.Guard.guarded KeyNet.Fast.Guard.allow
    (runKey 14 calendarInitialized Extension.long r 4)

theorem guarded_run (r : ℕ) : checkedRun r = (Call.body Call.admissible r).run := by
  funext F K T w
  simp only [checkedRun,KeyNet.Fast.Guard.guarded,KeyNet.Fast.Guard.allow,runKey,
    Call.body,Call.restricted,calendarBody,RadixTwo.body]
  exact CalendarTape.Guard.grant T _

theorem guarded_stage (r : ℕ) :
    KeyNet.stage calendar_fits (bitsNeeded calendar r 4) (checkedRun r) =
      (Call.machine Call.admissible r).keyGen := by
  rw [guarded_run]
  rfl

theorem checked (r : ℕ) : Built calendar_fits (Call.machine Call.admissible r) := by
  obtain ⟨v,_,h⟩ := KeyNet.Fast.Guard.calendarGuard
  let u := v+keyCost calendar (KeyNet.publicWidth calendarProfile) 14 Extension.long r 4+1
  refine ⟨KeyNet.work calendar_fits u,realize calendar_fits (Call.body Call.admissible r)
    calendar_safe ?_⟩
  change ∃ k, KeyNet.Complete (Call.machine Call.admissible r).keyGen (KeyNet.work calendar_fits u) k
  rw [← guarded_stage]
  obtain ⟨c,_,hc⟩ := h Extension.long r 4
  exact ⟨c,hc⟩

theorem checked_family {R : ℕ → ℕ} {d : ℕ} (hr : PolyCost R d) :
    Correctness.Family (fun _ => calendar_fits)
      (fun i => Call.machine Call.admissible (R i)) d := by
  obtain ⟨v,hk⟩ := KeyNet.Fast.Guard.calendarFamily (B:=fun _ => Extension.long)
    ((PolyCost.const _).weaken (Nat.zero_le d)) ((PolyCost.const _).weaken (Nat.zero_le d))
    hr ((PolyCost.const 4).weaken (Nat.zero_le d))
  have hr' : (fun i => checkedRun (R i)) = (fun i => (Call.body Call.admissible (R i)).run) :=
    funext (fun i => guarded_run _)
  unfold checkedRun at hr'
  rw [hr'] at hk
  exact assemble_family (fun _ => calendar_fits) (fun _ => calendar_safe)
    (fun _ => rfl) (fun _ => Or.inr rfl) ((PolyCost.const _).weaken (Nat.zero_le d))
    (fun i => Call.body Call.admissible (R i)) (e:=4*d) le_rfl hk

#print axioms small
#print axioms noisy
#print axioms indexed
#print axioms checked
#print axioms checked_family
end FastMachines

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

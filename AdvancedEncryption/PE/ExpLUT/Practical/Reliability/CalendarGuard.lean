import PE.ExpLUT.Practical.Reliability.CalendarDispatch
import PE.ExpLUT.Practical.Source.ExactCap.Profiles

/-! An exact arithmetic gate before anchor generation. Accepted and rejected tapes are both specified. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Guard
open Source Source.ExactCap Call Correctness
set_option maxRecDepth 2800

/-- The only additional check is on the signed Setup coefficients. No
factorization witness is supplied and no secret-key output is used. -/
def run (r : ℕ) (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool) (z : Buffers r) :=
  reply calendar_fits F (Queued.start (List.ofFn z.s))
    (fun K T => if calendarTest (centered T) then
      Queued.issue r (List.ofFn z.k) F K T else none)
    (fun K => Queued.deliver (List.ofFn z.e) x b K)

variable {r : ℕ} (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)

theorem grant {α : Type} (T : Trap calendar) (z : Option α) :
    (if calendarTest (centered T) then z else none) = onInput (Call.admissible T) z := by
  by_cases h : calendarTest (centered T) = true
  · rw [ite_eq_left h]
    exact (allow (test := Call.admissible T) ((ExactCap.calendar_iff T).mp h)).symm
  · rw [ite_eq_right h]
    exact (reject (test := Call.admissible T) (mt (ExactCap.calendar_iff T).mpr h)).symm

theorem run_eq (z : Buffers r) :
    run r F x b z = Queued.dispatch Call.admissible F x b z := by
  simp only [run,Queued.dispatch,grant]

theorem pointwise (z : Buffers r) :
    run r F x b z = (machine Call.admissible r).transcript (wiring calendar_fits F x b) (input z) := by
  rw [run_eq,Queued.dispatch_eq]
  exact Call.checked _ _ _ _

theorem correct (auth : F.result x = 0) (z : Buffers r) : Verdict b (run r F x b z) := by
  rw [pointwise]
  exact (Call.verified Call.admissible r F x b auth).1 _

def law (r : ℕ) := (fairBuffers r).map (run r F x b)

theorem joint (r : ℕ) : law F x b r =
    (machine Call.admissible r).tmJoint (wiring calendar_fits F x b) := by
  rw [law,funext (run_eq F x b)]
  exact Queued.joint F x b r

theorem failure (hr : 23 ≤ r) (auth : F.result x = 0) :
    chance (law F x b r) (fun y => y.2.2.2 ≠ [b]) ≤ ENNReal.ofReal (4391/10^18) := by
  rw [joint,← checked_joint]
  exact checked_failure F x b hr auth

theorem no_wrong (r : ℕ) (auth : F.result x = 0) :
    (law F x b r).toOuterMeasure (Wrong b) = 0 := by
  rw [joint,← checked_joint]
  exact Call.no_wrong F x b r auth

theorem comparison (r : ℕ) :
    CloseTo (law F x b r) (idealTranscript F x b r) (ENNReal.ofReal (30374/10^9)) := by
  rw [joint]
  exact compared self_covers r F x b

#print axioms pointwise
#print axioms correct
#print axioms joint
#print axioms failure
#print axioms no_wrong
#print axioms comparison
end Guard

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

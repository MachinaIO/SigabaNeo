import PE.ExpLUT.Practical.Reliability.CalendarAgreement

/-! End-to-end risk and distribution bounds for the packed model, both with and without the optional spectral guard. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open Call Correctness
set_option maxRecDepth 3100
local instance : NeZero calendar.ell := ⟨by decide⟩
variable {r : ℕ} (x : Attr calendar) (b : Bool)

/-- Charge the off-domain inputs once, regardless of the result there. -/
theorem compare_modes (r : ℕ) :
    CloseTo (distribution x b r false) (distribution x b r true)
      (ENNReal.ofReal (43906/10^19)) := by
  intro E
  simp only [distribution,PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (add_le_add le_rfl (excluded_probability r))
  refine le_trans (MeasureTheory.measure_mono ?_) (MeasureTheory.measure_union_le _ _)
  intro z hz
  by_cases e : excluded z
  · exact Or.inr e
  · left
    change observe true x b z ∈ E
    rw [← unguarded x b z e]
    exact hz

theorem guarded_tv (r : ℕ) :
    CloseTo (distribution x b r true) (idealTranscript date x b r)
      (ENNReal.ofReal (30374/10^9)) := by
  rw [joint]
  exact Call.compared self_covers r date x b

theorem indexed_tv (r : ℕ) :
    CloseTo (distribution x b r false) (idealTranscript date x b r)
      (ENNReal.ofReal (304/10^7)) := by
  refine ((compare_modes x b r).trans (guarded_tv x b r)).mono ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

variable (hw : window (x 0).val (x 1).val)
include hw

theorem guarded_no_wrong (r : ℕ) :
    (distribution x b r true).toOuterMeasure (Wrong b) = 0 := by
  rw [joint,← checked_joint]
  exact Call.no_wrong date x b r ((authorized x).mpr hw)

theorem indexed_wrong (r : ℕ) :
    (distribution x b r false).toOuterMeasure (Wrong b) ≤
      ENNReal.ofReal (43906/10^19) := by
  have hc := compare_modes x b r (Wrong b)
  rwa [guarded_no_wrong x b hw r,zero_add] at hc

theorem aborted_or_excluded (hr : 23 ≤ r) (guarded : Bool) :
    chance (fairBuffers r) (fun z => excluded z ∨ execute guarded x b z ≠ some b) ≤
      ENNReal.ofReal (4391/10^18) := by
  have h : ∀ z : Buffers r, ¬excluded z →
      observe guarded x b z = Call.emitted Call.admissible date x b z := by
    intro z hz
    cases guarded
    · rw [unguarded x b z hz,observe_eq]
    · exact observe_eq x b z
  refine le_trans (MeasureTheory.measure_mono ?_)
    (charge date x b hr ((authorized x).mpr hw) _ h)
  intro z hz
  refine Or.imp_right (fun hm he => hm ?_) hz
  have hd := (execute_eq guarded x b z).trans he
  cases hu : execute guarded x b z <;> simp [hu] at hd
  exact congrArg some hd

/-- Three independent, private, complete attempts. Only a successful
transcript is released. This is an opt-in protocol above the engine. -/
def privateTrials (r : ℕ) := Extension.retry ((distribution x b r true).map Restart.keep) 3

theorem private_trials (hr : 23 ≤ r) :
    privateTrials x b r none ≤ ENNReal.ofReal (1/2^128) ∧
      ∀ z, some z ∈ (privateTrials x b r).support → z.2.2.2 = [b] := by
  have h := Call.restart self_covers hr date x b ((authorized x).mpr hw)
  rw [privateTrials,joint,← Restart.trial,← Restart.fair (machine Call.admissible r) _
    (Correctness.valid calendar_fits (Call.body Call.admissible r) date x b)]
  exact h.2

#print axioms compare_modes
#print axioms guarded_tv
#print axioms indexed_tv
#print axioms guarded_no_wrong
#print axioms indexed_wrong
#print axioms aborted_or_excluded
#print axioms private_trials
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

import PE.ExpLUT.Practical.Reliability.CalendarChannelLaw

/-! Count the excluded or failed execution once, even if the original unguarded source returns any bit outside admission. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Bus.Channel
open Call Correctness
set_option maxRecDepth 3400
local instance : NeZero calendar.ell := ⟨by decide⟩
variable {r : ℕ} (s : Channel r → Device.Plan) (x : Attr calendar) (b : Bool)
    {μ : PMF (Channel r)} (hf : Fair μ) (hw : Block.window (x 0).val (x 1).val)
include hf hw

theorem guarded_no_wrong :
    (μ.map (observe s true x b)).toOuterMeasure (Wrong b) = 0 := by
  rw [joint s x b hf,← checked_joint]
  exact Call.no_wrong Block.date x b r ((Block.authorized x).mpr hw)

theorem indexed_wrong :
    (μ.map (observe s false x b)).toOuterMeasure (Wrong b) ≤
      ENNReal.ofReal (43906/10^19) := by
  have hc := compare s x b hf false (Wrong b)
  rwa [guarded_no_wrong s x b hf hw,zero_add] at hc

theorem outcome (hr : 23 ≤ r) (g : Bool) :
    chance μ (fun h => excluded h.view ∨ run s g x b h ≠ some b) ≤
      ENNReal.ofReal (4391/10^18) := by
  have he := Block.aborted_or_excluded x b hw hr g
  unfold Fair at hf
  rw [← hf,chance_map] at he
  refine le_trans (MeasureTheory.measure_mono ?_) he
  intro h v
  by_cases hh : excluded h.view
  · exact Or.inl hh
  · apply Or.inr
    have hv := Or.resolve_left v hh
    rw [run,Device.bit_eq _ _ _ _ _ (Or.inr hh)] at hv
    exact hv

def trials (μ : PMF (Channel r)) :=
  Extension.retry ((μ.map (observe s true x b)).map Restart.keep) 3

theorem private_trials (hr : 23 ≤ r) :
    trials s x b μ none ≤ ENNReal.ofReal (1/2^128) ∧
      ∀ y, some y ∈ (trials s x b μ).support → y.2.2.2 = [b] := by
  rw [trials,joint s x b hf,← Block.joint]
  exact Block.private_trials x b hw hr

#print axioms guarded_no_wrong
#print axioms indexed_wrong
#print axioms outcome
#print axioms private_trials
end Bus.Channel

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

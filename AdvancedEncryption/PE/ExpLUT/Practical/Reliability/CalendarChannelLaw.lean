import PE.ExpLUT.Practical.Reliability.CalendarChannelReplay

/-! The law permits arbitrary provider state outside this call, with the full joint byte distribution prescribed inside it. -/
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
set_option maxRecDepth 3200
variable {r : ℕ}

/-- Fairness is required jointly across the selected addresses only. -/
def Fair (μ : PMF (Channel r)) := μ.map view = fairBuffers r

def fairService (r : ℕ) (b : Bank) (ids : Ids) :=
  (fairBuffers r).map (provide b ids)

theorem feasible (r : ℕ) (b : Bank) (ids : Ids) : Fair (fairService r b ids) := by
  rw [Fair,fairService,PMF.map_comp]
  have he : view ∘ provide (r:=r) b ids = id := funext (stored b ids)
  rw [he,PMF.map_id]

variable (s : Channel r → Device.Plan) (x : Attr calendar) (b : Bool)
    {μ : PMF (Channel r)} (hf : Fair μ)
include hf

theorem joint :
    μ.map (observe s true x b) =
      (machine Call.admissible r).tmJoint (wiring calendar_fits Block.date x b) := by
  unfold Fair at hf
  rw [← Block.joint,Block.distribution,← hf,PMF.map_comp]
  exact congrArg (fun f => PMF.map f μ) (funext fun h => replay s true x b h (Or.inl rfl))

theorem off_domain : chance μ (fun h => excluded h.view) ≤ ENNReal.ofReal (43906/10^19) := by
  rw [← chance_map μ view excluded,hf]
  exact excluded_probability r

theorem compare (g : Bool) :
    CloseTo (μ.map (observe s g x b)) (μ.map (observe s true x b))
      (ENNReal.ofReal (43906/10^19)) := by
  intro E
  simp only [PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (add_le_add le_rfl (off_domain hf))
  refine le_trans (MeasureTheory.measure_mono ?_) (MeasureTheory.measure_union_le _ _)
  intro h hx
  by_cases e : excluded h.view
  · exact Or.inr e
  · left
    change observe s true x b h ∈ E
    rw [replay s true x b h (Or.inl rfl),← replay s g x b h (Or.inr e)]
    exact hx

theorem guarded_tv :
    CloseTo (μ.map (observe s true x b)) (idealTranscript Block.date x b r)
      (ENNReal.ofReal (30374/10^9)) := by
  rw [joint s x b hf]
  exact Call.compared self_covers r Block.date x b

theorem indexed_tv :
    CloseTo (μ.map (observe s false x b)) (idealTranscript Block.date x b r)
      (ENNReal.ofReal (304/10^7)) := by
  refine ((compare s x b hf false).trans (guarded_tv s x b hf)).mono ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

#print axioms feasible
#print axioms joint
#print axioms indexed_tv
end Bus.Channel

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

import PE.ExpLUT.Practical.Reliability.CalendarFixtureLocal

/-! The generated kernel has separate trial and candidate registers. Compare each branch with the host's flattened cursor. -/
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
namespace Fixture
open Bus Bus.Scalar Bus.Scalar.LoopSpec
set_option maxRecDepth 3200

variable {α : Type}

/-- A local trial resets at every new candidate. The generated kernel
skips the remainder of the current candidate on an out-of-range draw. -/
def advance (a : LoopSpec) (candidate n : ℕ) : Status α → Batch.Action (ℕ × ℕ) α
  | .ok x => .done x
  | .fault => .abort
  | .cutoff => if candidate+1 < a.candidates then .again (candidate+1,0) else .abort
  | .next => if n+1 < 128 then .again (candidate,n+1)
      else if candidate+1 < a.candidates then .again (candidate+1,0) else .abort

def jobs (r : ℕ) (ids : Ids) (a : LoopSpec) (i : ℕ)
    (kernel : Heap → ℕ → Status α) : ℕ → ℕ → ℕ → Option (Option α)
  | 0,_,_ => none
  | fuel+1,c,t =>
    let data := localWord r ids a.stage a.area i (fun _ => (a.gap c,t))
    let result := kernel data 0
    match advance a c t result with
    | .done x => some (some x)
    | .abort => match result with | .fault => none | _ => some none
    | .again (u,v) => jobs r ids a i kernel fuel u v

variable {r c t i : ℕ} {a : LoopSpec} (ids : Ids)
theorem started (ha : a.Fits r) (hi : i<a.jobs) (hc : c<a.candidates) (ht : t<128) :
    a.loaded (Bus.stage (service r ids).view a.stage) i (c*128+t)
      (localWord r ids a.stage a.area i (fun _ => (a.gap c,t))) 0 := by
  have hd : (c*128+t)/128=c := by omega
  have he : (c*128+t)%128=t := by omega
  rw [loaded,hd,he]
  exact words_eq ids (fun _ => (a.gap c,t)) hi (fun _ => ha.2.2 _ hc) (fun _ => ht)

theorem rank_next (hc : c<a.candidates) (ht : t<128) {u v : ℕ} {z : Status α}
    (h : advance a c t z = .again (u,v)) :
    u<a.candidates ∧ v<128 ∧ c*128+t < u*128+v ∧
    a.transition (c*128+t) z = .again (u*128+v) := by
  cases z with
  | ok | fault => contradiction
  | cutoff =>
    simp only [advance] at h
    split at h
    · injection h with he
      cases he
      have hx : a.candidates ≠ 1 := by omega
      rw [transition,ite_eq_right hx]
      exact ⟨by omega,by omega,by omega,congrArg Batch.Action.again (by omega)⟩
    · contradiction
  | next =>
    simp only [advance] at h
    split_ifs at h
    all_goals
      injection h with he
      cases he
      rw [transition]
      exact ⟨by omega,by omega,by omega,congrArg Batch.Action.again (by omega)⟩

#print axioms started
#print axioms rank_next

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

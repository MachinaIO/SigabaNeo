import PE.ExpLUT.Practical.Reliability.CalendarFixtureScalar

/-! Bound all local retry paths, with no arithmetic error or fuel exit on a valid draw. -/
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

variable {α : Type} {a : LoopSpec} {r c t i : ℕ} {z : Status α}

theorem rank_done {x : α} (h : advance a c t z = .done x) :
    a.transition (c*128+t) z = .done x := by
  cases z <;> simp only [advance] at h
  · rw [transition]; exact congrArg Batch.Action.done (Batch.Action.done.inj h)
  · split_ifs at h
  · split_ifs at h
  · contradiction

theorem rank_abort (hc : c<a.candidates) (ht : t<128) (h : advance a c t z = .abort) :
    a.transition (c*128+t) z = .abort ∨
      ∃ j, a.transition (c*128+t) z = .again j ∧ j ≥ 128*a.candidates := by
  cases z with
  | ok => contradiction
  | fault => exact Or.inl rfl
  | cutoff =>
    rw [advance] at h
    split at h
    · contradiction
    · rw [transition]
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨_,rfl,by omega⟩
  | next =>
    rw [advance] at h
    split_ifs at h
    exact Or.inr ⟨_,rfl,by omega⟩

theorem jobs_eq (ids : Ids) (ha : a.Fits r) (hi : i<a.jobs)
    {kernel : Heap → ℕ → Status α} {src : ℕ → Status α}
    (ok : a.Implements (Bus.stage (service r ids).view a.stage) i kernel src)
    (fuel : ℕ) (hc : c<a.candidates) (ht : t<128)
    (enough : 128*a.candidates ≤ c*128+t+fuel) :
    jobs r ids a i kernel fuel c t =
      some (Batch.single (a.control src) fuel (c*128+t)) := by
  induction fuel generalizing c t with
  | zero => omega
  | succ n ih =>
    obtain ⟨hj,he⟩ := ok _ _ _ (by omega : c*128+t < 128*a.candidates)
      (Fixture.started ids ha hi hc ht)
    rw [jobs,Batch.single,LoopSpec.control,ite_eq_right (by omega : ¬ c*128+t ≥ 128*a.candidates)]
    rw [hj]
    cases hz : advance a c t (src (c*128+t)) with
    | done x => rw [rank_done hz]
    | abort =>
      have hv : (match src (c*128+t) with | .fault => none | _ => some (none : Option α)) =
          some none := by cases hh : src (c*128+t) <;> first | rfl | exact (he hh).elim
      rcases rank_abort hc ht hz with hh|⟨k,hk,hu⟩
      · rw [hh];exact hv
      · rw [hk];dsimp only;rw [ended a src _ _ hu];exact hv
    | again u =>
      obtain ⟨v,w⟩ := u
      obtain ⟨h₁,h₂,h₃,h₄⟩ := rank_next hc ht hz
      rw [h₄]
      exact ih h₁ h₂ (by omega)

theorem bounded (ids : Ids) (ha : a.Fits r) (hi : i<a.jobs)
    {kernel : Heap → ℕ → Status α} {src : ℕ → Status α}
    (ok : a.Implements (Bus.stage (service r ids).view a.stage) i kernel src) :
    jobs r ids a i kernel (128*a.candidates) 0 0 =
      some (Batch.single (a.control src) (128*a.candidates) 0) :=
  jobs_eq ids ha hi ok _ ha.1 (by decide : 0<128) (by omega)

#print axioms jobs_eq
#print axioms bounded

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

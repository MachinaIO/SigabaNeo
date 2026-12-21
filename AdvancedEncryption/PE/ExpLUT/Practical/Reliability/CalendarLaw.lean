import PE.ExpLUT.Practical.Reliability.CalendarEntropy
import PE.ExpLUT.Practical.Reliability.CalendarGuarantee

/-! The joint law from three fair byte stores and the exact input event on which a rule can change the outcome. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Call
open Correctness SpectralSampler

variable {r : ℕ} (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)

def replyLaw (r : ℕ) (g : Policy calendar) :=
  (fairBuffers r).map (emitted g F x b)

theorem checked_joint (r : ℕ) :
    replyLaw F x b r admissible =
      (machine admissible r).tmJoint (wiring calendar_fits F x b) := by
  have hi := fair_input admissible r
  unfold fair at hi
  rw [Core.tmJoint_tape (machine admissible r) _ (Correctness.valid calendar_fits (body admissible r) F x b),
    ← hi, PMF.map_comp]
  exact congrArg (fun f => (fairBuffers r).map f) (funext (checked F x b))

theorem checked_failure (hr : 23 ≤ r) (auth : F.result x = 0) :
    chance (replyLaw F x b r admissible) (fun y => y.2.2.2 ≠ [b]) ≤ ENNReal.ofReal (4391/10^18) := by
  rw [checked_joint]
  exact closed self_covers hr F x b auth

theorem no_wrong (r : ℕ) (auth : F.result x = 0) :
    (replyLaw F x b r admissible).toOuterMeasure (Wrong b) = 0 := by
  rw [checked_joint]
  exact (verified admissible r F x b auth).2.2

/-- The excluded event depends on the prefix of the store alone.
An upstream Setup abort is not a spectral rejection. -/
def excluded (z : Buffers r) :=
  ∃ K T, master z = some (K,T) ∧ ¬admissible T

theorem master_prefix (z : Buffers r) :
    master z = FinitePE.setup calendar factors (slot (input z) 0 (setupBits calendar)) := by
  have h : setupBits calendar = (tape (List.ofFn z.s)).length := by
    rw [tape_size,List.length_ofFn,setup_size]
  rw [FinitePE.slot,List.drop_zero,h,input,flatten,tape_append,List.take_left]
  exact Load.setup_eq _ (by rw [List.length_ofFn])

theorem prefix_law {α β : Type} (μ : PMF α) (read : α → Tape) (result : α → β)
    (f : Tape → β) {n N : ℕ} (hn : n ≤ N) (h : μ.map read = fair N)
    (he : ∀ z, result z = f (FinitePE.slot (read z) 0 n)) :
    μ.map result = (fair n).map f := by
  have hs : (μ.map read).map (fun a => FinitePE.slot a 0 n) = fair n := by
    rw [h]
    exact slot_law (by simpa using hn)
  rw [← hs,PMF.map_comp,PMF.map_comp]
  exact congrArg (fun g => μ.map g) (funext he)

theorem master_law (r : ℕ) :
    (fairBuffers r).map master = setupLaw calendar := by
  refine prefix_law (fairBuffers r) input master (FinitePE.setup calendar factors)
    (n := setupBits calendar) (N := (machine all r).tapeLength) ?_ (fair_input all r) master_prefix
  have hs : (machine all r).setup.coinCount = setupBits calendar := rfl
  rw [Core.tapeLength,hs]
  exact Nat.le_add_right _ _

theorem excluded_probability (r : ℕ) :
    chance (fairBuffers r) excluded ≤ ENNReal.ofReal (43906/10^19) := by
  have he := (TrapLaw.admission calendarProfile 21000 rfl (by decide)).trans calendar_admission
  rw [TrapLaw.excluded,← master_law r,chance_map] at he
  exact he

theorem outside_equal (z : Buffers r) (hz : ¬excluded z) (g : Policy calendar)
    (hg : Covers g) : emitted g F x b z = emitted admissible F x b z := by
  have h (K T) (e : master z = some (K,T)) : admissible T := by
    by_contra bad
    exact hz ⟨K,T,e,bad⟩
  rw [emitted,emitted]
  cases he : master z with
  | none => simp only [reply]
  | some a =>
    obtain ⟨K,T⟩ := a
    simp only [reply,allow (h K T he),allow (hg T (h K T he))]

/-- All output differences are charged to the same event, also for
policies that continue on numerically unsupported inputs. -/
theorem reply_close (r : ℕ) (g : Policy calendar) (hg : Covers g) :
    CloseTo (replyLaw F x b r g) (replyLaw F x b r admissible) (ENNReal.ofReal (43906/10^19)) := by
  intro E
  simp only [replyLaw, PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (add_le_add le_rfl (excluded_probability r))
  refine le_trans (MeasureTheory.measure_mono ?_) (MeasureTheory.measure_union_le _ _)
  intro z hz
  by_cases e : excluded z
  · exact Or.inr e
  · left
    change emitted admissible F x b z ∈ E
    rw [← outside_equal F x b z e g hg]
    exact hz

#print axioms checked_joint
#print axioms checked_failure
#print axioms no_wrong
#print axioms excluded_probability
#print axioms reply_close
end Call

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

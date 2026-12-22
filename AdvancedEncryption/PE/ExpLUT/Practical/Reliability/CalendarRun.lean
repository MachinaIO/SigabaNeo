import PE.ExpLUT.Practical.Reliability.CalendarRecord
import PE.ExpLUT.Practical.Reliability.CalendarGuard

/-! The packed indexed engine, its early-abort bit and its wire observation. No ciphertext or key serialization is used to compute the bit. -/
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
open Call Correctness Source.ExactCap
set_option maxRecDepth 2600

/-- With the optional guard disabled this is the indexed column driver.
With it enabled, reject before entering KeyGen if the input is inadmissible. -/
def permit (guarded : Bool) (T : Trap calendar) : Bool :=
  match guarded with
  | true => calendarTest (Source.centered T)
  | false => true

variable {r : ℕ} (guarded : Bool) (x : Attr calendar) (b : Bool) (z : Buffers r)

def selectKey (K : PK calendar) (T : Trap calendar) :=
  if permit guarded T then issue r (List.ofFn z.k) K T else none

/-- Fail fast and return only the decoded bit, matching runIndexedInput. -/
def execute : Option Bool :=
  (start (List.ofFn z.s)).bind fun p =>
    (selectKey guarded z p.1 p.2).bind fun a =>
      (query (List.ofFn z.e) x b).bind (answer r (List.ofFn z.k) p.1 a)

/-- Full observation. Queries use their independent stage even on a key
abort. This extra observation leaves the short-circuit bit unchanged. -/
def observe : Core.Transcript :=
  match start (List.ofFn z.s) with
  | none => ([],[],[],[])
  | some (K,T) =>
    record r (List.ofFn z.k) K T (selectKey guarded z K T) (query (List.ofFn z.e) x b)

theorem execute_eq :
    (execute guarded x b z).toList = (observe guarded x b z).2.2.2 := by
  unfold execute observe
  cases start (List.ofFn z.s) with
  | none => rfl
  | some p => cases p; rfl

theorem starts : start (List.ofFn z.s) = Call.master z := by
  unfold Call.master
  rw [start_eq _ (by rw [List.length_ofFn]),Load.setup_eq _ (by rw [List.length_ofFn])]

theorem opened {K : PK calendar} {T : Trap calendar}
    (hs : Call.master z = some (K,T)) (ha : Call.admissible T) :
    record r (List.ofFn z.k) K T (issue r (List.ofFn z.k) K T)
      (query (List.ofFn z.e) x b) =
    serialize calendar_fits date K T (Job.issue r (List.ofFn z.k) date K T)
      (Load.encryptStore (List.ofFn z.e) x b K) := by
  rw [Call.master,Load.setup_eq _ (by rw [List.length_ofFn])] at hs
  rw [record_eq,realized _ _ K T hs ha (by rw [List.length_ofFn]),query_eq,Queued.deliver_eq]

theorem granted (T : Trap calendar) : permit true T = true ↔ Call.admissible T := by
  rw [permit]
  exact calendar_iff T

theorem observe_eq :
    observe true x b z = Call.emitted Call.admissible date x b z := by
  rw [observe,starts,Call.emitted]
  cases hs : Call.master z with
  | none => rfl
  | some p =>
    obtain ⟨K,T⟩ := p
    simp only [reply,selectKey]
    by_cases h : permit true T = true
    · rw [ite_eq_left h,allow ((granted T).mp h)]
      exact opened x b z hs ((granted T).mp h)
    · rw [ite_eq_right h,reject (mt (granted T).mpr h),empty_eq,query_eq,Queued.deliver_eq]

theorem unguarded (hz : ¬excluded z) :
    observe false x b z = observe true x b z := by
  rw [observe,observe,starts]
  cases hs : Call.master z with
  | none => rfl
  | some p =>
    obtain ⟨K,T⟩ := p
    have ha : admissible T := by
      by_contra h
      exact hz ⟨K,T,hs,h⟩
    simp only [selectKey,(granted T).mpr ha,show permit false T = true from rfl,ite_true]

#print axioms execute_eq
#print axioms observe_eq
#print axioms unguarded
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

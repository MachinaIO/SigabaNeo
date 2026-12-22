import PE.ExpLUT.Practical.Reliability.CalendarFixtureIssue
import PE.ExpLUT.Practical.Reliability.CalendarFixtureSpan
import PE.ExpLUT.Practical.Reliability.CalendarPhysicalRun

/-! Full deterministic regression with indexed setup and encryption and on-device test words for every part of KeyGen. No distributional premise on the generator. -/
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
open Bus Call Correctness RadixTwo
set_option maxRecDepth 3200

local instance : NeZero calendar.ell := ⟨by decide⟩
variable (s : Device.Plan) (r : ℕ) (ids : Ids) (g : Bool)
    (x : Attr calendar) (b : Bool)


def selectKey (K : PK calendar) (T : Trap calendar) :=
  if Block.permit g T then issue s r ids K T (Device.cpu (service r ids).view) else none

def execute : Option Bool :=
  (Block.start (List.ofFn (service r ids).view.s)).bind fun p =>
    (selectKey s r ids g p.1 p.2).bind fun a =>
      (Block.query (List.ofFn (service r ids).view.e) x b).bind (Block.answer r (List.ofFn (service r ids).view.k) p.1 a)

def observe : Core.Transcript :=
  match Block.start (List.ofFn (service r ids).view.s) with
  | none => ([],[],[],[])
  | some (K,T) =>
    Block.record r (List.ofFn (service r ids).view.k) K T (selectKey s r ids g K T)
      (Block.query (List.ofFn (service r ids).view.e) x b)

theorem execute_eq :
    (execute s r ids g x b).toList = (observe s r ids g x b).2.2.2 := by
  unfold execute observe
  cases Block.start (List.ofFn (service r ids).view.s) with
  | none => rfl
  | some p => cases p; rfl

theorem observe_eq (h : g = true ∨ ¬excluded (service r ids).view) :
    observe s r ids g x b = Block.observe g x b (service r ids).view := by
  rw [observe,Block.observe,Block.starts]
  cases hs : Call.master (service r ids).view with
  | none => rfl
  | some p =>
    obtain ⟨K,T⟩ := p
    simp only [selectKey,Block.selectKey]
    by_cases he : Block.permit g T = true
    · have ha : admissible T := by
        rcases h with rfl|hz
        · exact (Block.granted T).mp he
        · by_contra hn
          exact hz ⟨K,T,hs,hn⟩
      rw [ite_eq_left he,ite_eq_left he,
        issue_eq s r ids K T (Device.cpu_matches (service r ids).view hs) ha]
      rfl
    · rw [ite_eq_right he,ite_eq_right he]

theorem bit_eq (h : g = true ∨ ¬excluded (service r ids).view) :
    execute s r ids g x b = Block.execute g x b (service r ids).view := by
  apply Device.list_inj
  rw [execute_eq,observe_eq s r ids g x b h,Block.execute_eq]

theorem pointwise :
    observe s r ids true x b =
      (machine Call.admissible r).transcript (wiring calendar_fits Block.date x b) (input (service r ids).view) := by
  rw [observe_eq s r ids _ _ _ (Or.inl rfl),Block.pointwise]

theorem original (hz : ¬excluded (service r ids).view) :
    observe s r ids false x b =
      (calendarProtocol r).transcript (wiring calendar_fits Block.date x b) (input (service r ids).view) := by
  rw [observe_eq s r ids _ _ _ (Or.inr hz),Block.original x b (service r ids).view hz]

theorem bit (hw : Block.window (x 0).val (x 1).val)
    (hg : g = true ∨ ¬excluded (service r ids).view) (v : Bool) (he : execute s r ids g x b = some v) :
    v = b := by
  rw [bit_eq _ _ _ _ _ _ hg] at he
  cases g with
  | true => exact Block.guarded_bit x b hw (service r ids).view v he
  | false => exact Block.indexed_bit x b hw (service r ids).view (hg.resolve_left Bool.false_ne_true) v he

#print axioms pointwise
#print axioms original
#print axioms bit

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

import PE.ExpLUT.Practical.Reliability.CalendarRun

/-! All-input bit correctness on the actual calendar interval and exact fair-store transcript equality. -/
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
open Call Correctness RadixTwo
set_option maxRecDepth 3100

local instance : NeZero calendar.ell := ⟨by decide⟩
variable {r : ℕ} (x : Attr calendar) (b : Bool)

/-- Leap-day window of the two-table calendar program. -/
def window (m d : ℕ) : Prop :=
  m=1 ∧ 15≤d ∧ d≤31 ∨ m=2 ∧ 1≤d ∧ d≤29 ∨ m=3 ∧ 1≤d ∧ d≤15

theorem authorized :
    date.result x = 0 ↔ window (x 0).val (x 1).val := by
  rw [date,PackedEval.date_result]
  exact PackedEval.dates _ _

theorem pointwise (z : Buffers r) :
    observe true x b z =
      (machine Call.admissible r).transcript (wiring calendar_fits date x b) (input z) :=
  (observe_eq x b z).trans (Call.checked date x b z)

theorem original (z : Buffers r) (hz : ¬excluded z) :
    observe false x b z =
      (calendarProtocol r).transcript (wiring calendar_fits date x b) (input z) := by
  rw [unguarded x b z hz,observe_eq,← outside_equal date x b z hz Call.all (fun _ _ => trivial)]
  exact Call.original date x b z (fun K T h => by
    by_contra bad
    exact hz ⟨K,T,h,bad⟩)

theorem authorized_result (hw : window (x 0).val (x 1).val) (z : Buffers r) :
    Verdict b (observe true x b z) := by
  rw [pointwise]
  exact (Call.verified Call.admissible r date x b ((authorized x).mpr hw)).1 _

theorem guarded_bit (hw : window (x 0).val (x 1).val)
    (z : Buffers r) (v : Bool) (h : execute true x b z = some v) : v = b := by
  have hv := execute_eq true x b z
  rw [h,Option.toList_some] at hv
  have ok := authorized_result x b hw z
  have good := ok.2.mpr (fun bad => List.cons_ne_nil v [] (hv.trans (ok.1.mpr bad)))
  exact (List.cons.inj (hv.trans good)).1

theorem indexed_bit (hw : window (x 0).val (x 1).val)
    (z : Buffers r) (hz : ¬excluded z) (v : Bool) (h : execute false x b z = some v) : v = b := by
  have hv := execute_eq false x b z
  rw [h,unguarded x b z hz,← execute_eq] at hv
  apply guarded_bit x b hw z v
  cases e : execute true x b z <;> simp [e] at hv
  exact congrArg some hv.symm

def distribution (r : ℕ) (guarded : Bool) :=
  (fairBuffers r).map (observe guarded x b)

theorem joint (r : ℕ) :
    distribution x b r true = (machine Call.admissible r).tmJoint (wiring calendar_fits date x b) := by
  rw [distribution,funext (observe_eq x b)]
  exact checked_joint date x b r

#print axioms pointwise
#print axioms original
#print axioms guarded_bit
#print axioms indexed_bit
#print axioms joint
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

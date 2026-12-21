import PE.ExpLUT.Practical.Reliability.CalendarColumn

/-! Whole KeyGen from external packets, including logical rejection and inclusive column cutoffs. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Job
open SpectralSampler

local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

variable (r : ℕ) (l : List Packet) (F : FinitePE.BP calendar) (K : PK calendar) (T : Trap calendar)

/-- Each row starts from the common column target and may only
read its own attempt range, even after an earlier cutoff. -/
def anchors (v : Key calendar) :=
  gather fun i : Fin calendar.W => row r l (target K T F v i) i

def issue : Option (Key calendar) :=
  (Cursor.physicalExtension r l).bind fun u =>
    let v := Extension.inflate calendar u
    (anchors r l F K T v).bind (checkedKey v)

theorem anchors_eq (hl : keyWords r ≤ l.length) (ha : Source.Admitted calendarProfile T 21000)
    (v : Key calendar) :
    anchors r l F K T v =
      (RadixTwo.rows 14 calendarProfile tabs r F K T v).read
        (Extension.indexed Extension.long (Extension.encode calendar) Cursor.slotCount
          (ColumnRetry.region calendar r) 4 (tape l)).2 := by
  rw [RadixTwo.addressed]
  exact congrArg gather (funext fun i => row_eq r l hl (target K T F v i) ha i)

theorem issue_eq (hl : keyWords r ≤ l.length) (ha : Source.Admitted calendarProfile T 21000) :
    issue r l F K T = (RadixTwo.calendarBody r).run F K T (tape l) := by
  simp only [issue,Cursor.extension_eq r l hl,anchors_eq r l F K T hl ha,
    RadixTwo.calendarBody,RadixTwo.body,RadixTwo.key,Extension.readKey,RadixTwo.collect,tabs]

#print axioms issue_eq
end Job

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

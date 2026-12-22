import PE.ExpLUT.Practical.Reliability.CalendarOffline

/-! Calendar key generation from packed public evaluation through a signed row key, with terminal-extension replay from the original tape. -/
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
open PackedRing
set_option maxRecDepth 3700
local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

abbrev Disk := Fin calendar.W → AnchorInt

def columns (x : Disk) : Fin calendar.W → Column calendar := fun i => encodeAnchor (x i)

def expand (v : Key calendar) (a : Disk) := FinitePE.assemble v (columns a)

variable (r : ℕ) (l : List Packet) (K : PK calendar) (T : Trap calendar)

def issue : Option Disk :=
  (sample r l).bind fun draws => rows r l K T (targets K (vector draws))

/-- This replay represents the physical key as a full finite key
for comparison only. The device stores the signed rows and the
invocation handle and reuses the same extension locations. -/
def materialize (a : Disk) := (sample r l).map fun x => expand (vector x) a
def materialized := (issue r l K T).bind (materialize r l)

theorem stored_range {a : Disk} (h : issue r l K T = some a) (i : Wave) (j : Coordinate calendar) :
    |a i j| ≤ 2610114297 := by
  obtain ⟨x,_,he⟩ := Option.bind_eq_some_iff.mp h
  exact (stored r l K T (targets K (vector x)) he i).1 j

theorem issued_coins {a : Disk} (h : issue r l K T = some a) :
    ∃ x, sample r l = some x ∧ materialize r l a = some (expand (vector x) a) := by
  obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨x,hx,by rw [materialize,hx,Option.map_some]⟩

theorem checked {v : Key calendar} (hv : restricted v) {a : Disk}
    (h : rows r l K T (targets K v) = some a) :
    checkedKey v (columns a) = some (expand v a) := by
  have he : ∀ i, Extension.boundedColumn (columns a i) := by
    intro i
    have hw := (stored r l K T (targets K v) h i).1
    have hz := cutoff_iff (x := a i) (fun j => (hw j).trans_lt (by decide))
    apply hz.mp
    rw [cutoff,within_eq]
    intro j k
    have ha : |signedRow (a i) j k| ≤ 2610114297 := by
      refine Fin.addCases (motive := fun j : Fin (calendar.mBar+calendar.tau) =>
        |signedRow (a i) j k| ≤ 2610114297) ?_ ?_ j
      · intro u
        simp only [signedRow,Fin.addCases_left]
        exact hw (.inl u,k)
      · intro u
        simp only [signedRow,Fin.addCases_right]
        exact hw (.inr u,k)
    exact abs_le.mp ha
  have ha := (Extension.assemble_bounded calendar_algOK v (columns a) hv).mpr he
  unfold zabs at ha
  rw [checkedKey,ite_eq_left ha]
  rfl

theorem realized {w : List Bool} (hs : FinitePE.setup calendar factors w = some (K,T))
    (ha : Source.Admitted calendarProfile T 21000) (hl : keyWords r ≤ l.length) :
    materialized r l K T = Job.issue r l date K T := by
  rw [materialized,issue,Job.issue,← Batch.extensions_eq,← sample_map]
  cases hu : sample r l with
  | none => rw [Option.bind_none,Option.bind_none,Option.map_none,Option.bind_none]
  | some u =>
    have hv := bounded_vector hu
    let v := vector u
    have hm : (rows r l K T (targets K v)).map columns = Job.anchors r l date K T v :=
      rows_eq r l K T _ date v hs ha hl (fun i => targets_eq K v i hv T)
    rw [Option.bind_some,Option.map_some,Option.bind_some]
    change (rows r l K T (targets K v)).bind (materialize r l) =
      (Job.anchors r l date K T v).bind (checkedKey v)
    rw [← hm]
    cases h : rows r l K T (targets K v) with
    | none => rw [Option.bind_none,Option.map_none,Option.bind_none]
    | some a =>
      rw [Option.bind_some,Option.map_some,Option.bind_some,materialize,hu,Option.map_some]
      exact (checked r l K T hv h).symm

theorem issued {w : List Bool} (hs : FinitePE.setup calendar factors w = some (K,T))
    (ha : Source.Admitted calendarProfile T 21000) (hl : keyWords r ≤ l.length) :
    materialized r l K T = (RadixTwo.calendarBody r).run date K T (tape l) :=
  (realized r l K T hs ha hl).trans (Job.issue_eq r l date K T hl ha)

#print axioms stored_range
#print axioms realized
#print axioms issued
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

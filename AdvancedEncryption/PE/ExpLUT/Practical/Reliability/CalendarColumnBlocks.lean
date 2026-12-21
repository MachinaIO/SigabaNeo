import PE.ExpLUT.Practical.Reliability.CalendarPreimage

/-! The eight-row active mask, in-place retry and 32-block signed key buffer with every equation checked. -/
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
set_option maxRecDepth 3100

variable (r : ℕ) (l : List Packet) (K : PK calendar) (T : Trap calendar)
    (Y : Fin calendar.W → Memory)

def rowRun (i : Fin calendar.W) (mask : Option AnchorInt) :=
  Queued.complete (fun t => prepare l (columnBase r i t) T)
    (fun t => finish l (columnBase r i t) K T (Y i)) mask 0 r

def startRow (i : Fin calendar.W) := prepare l (columnBase r i 0) T

def batch (a : Fin 32) :=
  let active := fun k => startRow r l T (Queued.rank.symm (a,k))
  gather fun k => rowRun r l K T Y (Queued.rank.symm (a,k)) (active k)

def rows :=
  (gather (batch r l K T Y)).map fun z i => z (Queued.rank i).1 (Queued.rank i).2

theorem row_run (i : Fin calendar.W) :
    rowRun r l K T Y i (startRow r l T i) =
      Extension.first r (fun t => candidate l (columnBase r i t) K T (Y i)) := by
  rw [rowRun,startRow,Queued.complete_eq]
  simp only [Batch.seek,zero_add,candidate]

theorem rows_run :
    rows r l K T Y = gather (fun i => rowRun r l K T Y i (startRow r l T i)) := by
  unfold rows batch
  apply Option.ext
  intro x
  rw [Option.map_eq_some_iff,Batch.gathered]
  constructor
  · rintro ⟨z,h,rfl⟩ i
    have he := GeneratedKey.gather_at _ (GeneratedKey.gather_at _ h (Queued.rank i).1)
      (Queued.rank i).2
    simp only [Prod.mk.eta,Equiv.symm_apply_apply] at he
    exact he
  · intro h
    exact ⟨fun a k => x (Queued.rank.symm (a,k)),Batch.gathered.mpr fun a =>
      Batch.gathered.mpr fun k => h _,funext fun i => congrArg x (Queued.rank.symm_apply_apply i)⟩

theorem stored {x : Fin calendar.W → AnchorInt} (h : rows r l K T Y = some x)
    (i : Fin calendar.W) :
    (∀ j, |x i j| ≤ 2610114297) ∧ empty (equation K (Y i) (x i)) = true := by
  rw [rows_run] at h
  have he := GeneratedKey.gather_at _ h i
  rw [row_run] at he
  obtain ⟨t,ht⟩ := ColumnRetry.first_some he
  have hk := kept l (columnBase r i t) K T (Y i) ht
  exact ⟨safe_store hk.1,hk.2⟩

variable (F : FinitePE.BP calendar) (v : Key calendar)
local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

theorem rows_eq {w : List Bool} (hs : FinitePE.setup calendar factors w = some (K,T))
    (ha : Source.Admitted calendarProfile T 21000) (hl : keyWords r ≤ l.length)
    (hy : ∀ i, Spec (Y i) (target K T F v i).u) :
    (rows r l K T Y).map (fun x i => encodeAnchor (x i)) = Job.anchors r l F K T v := by
  rw [rows_run,Job.anchors]
  rw [Signed.gather_map _ (fun _ => encodeAnchor)]
  refine congrArg gather (funext fun i => ?_)
  rw [row_run,Cursor.map_first,Job.row]
  refine congrArg (Extension.first r) (funext fun t => ?_)
  exact candidate_eq l _ K (Y i) (target K T F v i) (setup_master hs) ha
    (Queued.extent r l i hl t) (matches_of_published K
      (GeneratedKey.setup_published calendar_fits factors w hs) F v i) (hy i)

#print axioms stored
#print axioms rows_eq
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

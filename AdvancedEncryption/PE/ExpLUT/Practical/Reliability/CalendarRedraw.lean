import PE.ExpLUT.Practical.Reliability.CalendarStaged
import PE.ExpLUT.Practical.Reliability.CalendarKey

/-! The first masked perturbation and singleton redraws implement the allocated column loop without sharing counters. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Queued
set_option maxRecDepth 2600

/-- Attempt zero uses its saved active mask and result. Later attempts
overwrite a single row. A failed check only advances the current cursor. -/
def complete {α β : Type} (prepare : ℕ → Option α) (finish : ℕ → α → Option β)
    (saved : Option α) (i : ℕ) : ℕ → Option β
  | 0 => none
  | n+1 =>
    let slot := if i = 0 then saved else prepare i
    match slot.bind (finish i) with
    | some x => some x
    | none => complete prepare finish saved (i+1) n

theorem complete_eq {α β : Type} (prepare : ℕ → Option α) (finish : ℕ → α → Option β)
    (i n : ℕ) :
    complete prepare finish (prepare 0) i n =
      Batch.seek (fun t => (prepare t).bind (finish t)) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [complete,Batch.front]
    have ht : (if i = 0 then prepare 0 else prepare i) = prepare i := by
      by_cases h : i = 0 <;> simp [h]
    rw [ht,ih]
    cases (prepare i).bind (finish i) <;> rfl

variable (r : ℕ) (l : List Packet) (I : Input calendar) (i : Fin calendar.W)

def initial := prepare l (columnBase r i 0) I

def redraw (mask : Option (Column calendar)) :=
  complete (fun t => prepare l (columnBase r i t) I)
    (fun t y => ColumnRetry.check (finish l (columnBase r i t) I y)) mask 0 r

theorem extent (h : keyWords r ≤ l.length) (t : Fin r) :
    columnBase r i t+B ≤ l.length := by
  have he := (inside i t ⟨B-1,by decide⟩).2
  change columnBase r i.val t.val + (B-1) < columnEnd r at he
  unfold keyWords at h
  unfold B at *
  omega

theorem masked {α : Type} (x : Option α) (f : α → Option (Column p)) :
    (x.bind fun y => ColumnRetry.check (f y)) = ColumnRetry.check (x.bind f) := by
  cases x with
  | some _ => rfl
  | none => exact ((ColumnRetry.check_none none).mpr (by simp [Extension.badColumn])).symm

theorem row_eq (h : keyWords r ≤ l.length) :
    redraw r l I i (initial r l I i) = Job.row r l I i := by
  unfold redraw initial
  rw [complete_eq]
  simp only [Batch.seek,zero_add,Job.row]
  refine congrArg (Extension.first r) (funext fun t => ?_)
  rw [← column_eq l _ I (extent r l i h t),column]
  exact masked (prepare l (columnBase r i t) I) (finish l (columnBase r i t) I)

/-- The original packed anchors and all redraws live in disjoint
rectangular rows. The local position of a flattened coefficient is
independent of the attempt number. -/
def pitch := 295*32768
def laneAddress (a : Fin 8) (k : Fin pitch) := a.val*pitch+k.val

theorem lane_injective (a b : Fin 8) (x y : Fin pitch) :
    laneAddress a x = laneAddress b y ↔ a = b ∧ x = y := by
  unfold laneAddress
  have hx : x.val < 295*32768 := x.isLt
  have hy : y.val < 295*32768 := y.isLt
  simp only [pitch,Fin.ext_iff]
  omega

theorem lane_bound (a : Fin 8) (x : Fin pitch) : laneAddress a x < 8*pitch := by
  have := a.isLt
  have hx : x.val < 295*32768 := x.isLt
  unfold laneAddress pitch
  omega

#print axioms complete_eq
#print axioms row_eq
#print axioms lane_injective
end Queued

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

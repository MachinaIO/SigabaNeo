import PE.ExpLUT.Practical.Reliability.CalendarScheduleTile

/-! Eight simultaneous lanes on the first pass followed by single-lane, per-row attempts with no extra reads. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Device
open PackedSampler
open PackedRing (AnchorInt Memory)
set_option maxRecDepth 3000

structure Plan where
  initial : Fin 32 → Launch 8
  redraw : Fin calendar.W → ℕ → Launch 1

variable (s : Plan) (r : ℕ) (l : List Packet) (K : PK calendar) (T : Trap calendar)
    (Y : Fin calendar.W → Memory)

def offsets (a : Fin 32) : Starts := fun k => columnBase r (8*a.val+k) 0

def first (ms : Master) (a : Fin 32) (k : Fin 8) :=
  ordered ms (s.initial a) l (offsets r a) k.val

def later (ms : Master) (i : Fin calendar.W) (t : ℕ) :=
  ordered ms (s.redraw i t) l (fun _ => columnBase r i t) 0

def row (ms : Master) (i : Fin calendar.W) (saved : Option AnchorInt) :=
  Queued.complete (later s r l ms i)
    (fun t => Block.finish l (columnBase r i t) K T (Y i)) saved 0 r

def batch (ms : Master) (a : Fin 32) :=
  let active := first s r l ms a
  gather fun k => row s r l K T Y ms (Queued.rank.symm (a,k)) (active k)

def rows (ms : Master) :=
  (gather (batch s r l K T Y ms)).map fun z i => z (Queued.rank i).1 (Queued.rank i).2

theorem complete_congr {α β : Type} (f g : ℕ → Option α) (finish : ℕ → α → Option β)
    (x y : Option α) (j n : ℕ)
    (h0 : j = 0 → 0 < n → x = y)
    (h : ∀ i, j ≤ i → i < j+n → i ≠ 0 → f i = g i) :
    Queued.complete f finish x j n = Queued.complete g finish y j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Queued.complete,Queued.complete]
    have he : (if j=0 then x else f j) = if j=0 then y else g j := by
      split
      · exact h0 (by assumption) (by omega)
      · exact h j le_rfl (by omega) (by assumption)
    have ht := ih (j+1) (by omega) (fun i hi hn hz => h i (by omega) (by omega) hz)
    rw [he,ht]

#print axioms complete_congr
end Device

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

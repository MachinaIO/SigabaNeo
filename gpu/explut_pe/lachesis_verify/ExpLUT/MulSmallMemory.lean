import ExpLUT.MulTable
import ExpLUT.MulFwdMemory

/-! Sequential reads of the reversed private spectrum followed by the four table and digit passes. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Runs Stable)
variable {p : MulUpdate} {h : Heap} {u : ByteMemory} {m : Bytes} {j i n : Nat}

private theorem load4 (ok : p.Good) (h4 : p.L=4) (h : Heap)
    (row : Block p.toLane m 0 (words p.L) p.spectrum) (len : i+n=64) :
    Runs p.toLane h m (unroll p.grab i n) m := by
  induction n generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ n ih =>
    have slot := row (63-i) (by rw [h4]; change 63-i < 128; omega)
    rw [Nat.zero_add] at slot
    exact (mul_private_read h (by rw [h4]; change 63-i < 384; omega)
      (stage_bounds ok _).2 slot).append (ih (by omega))

private theorem fourDigit (ok : p.Good) (h4 : p.L=4) (data : Tables p u) (st : Stable h u m)
    (hj : j<4) (len : i+n=16) :
    Runs p.toLane h m (unroll (Point.followAccess (Point.layout4 j) p.data4 (p.line j)) i n) m := by
  induction n generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ n ih =>
    have r := stage_rhs (j := j) (i := i) ok data st (by omega) (by omega)
    rw [spec,MulUpdate.dataAt,ite_eq_left h4,ite_eq_left h4] at r
    exact r.append (ih (by omega))

private theorem fourRows (ok : p.Good) (h4 : p.L=4) (data : Tables p u) (st : Stable h u m)
    (len : j+n=4) : Runs p.toLane h m (unroll p.point4 j n) m := by
  induction n generalizing j with
  | zero => exact Runs.nil _ _ _
  | succ n ih =>
    have r := stage_table (j := j) ok data st (by omega)
    rw [spec,MulUpdate.dataAt,ite_eq_left h4,ite_eq_left h4] at r
    have xs := fourDigit (j := j) (i := 1) (n := 15) ok h4 data st (by omega) rfl
    exact (r.append xs).append (ih (by omega))

end MulStage
open MulStage Replay LachesisReplayLink
open MulTail (Runs Stable)
open Switch (words)

theorem stage_small_memory {p : MulUpdate} {h : Heap} {u : ByteMemory} {m : Bytes}
    (ok : p.Good) (h4 : p.L=4) (data : Tables p u) (st : Stable h u m)
    (row : Block p.toLane m 0 (words p.L) p.spectrum) :
    Runs p.toLane h m p.small m :=
  (MulStage.load4 ok h4 h row rfl).append (MulStage.fourRows ok h4 data st rfl)

#print axioms stage_small_memory
end ExpLUT

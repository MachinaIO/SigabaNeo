import ExpLUT.ReduceCode
import ExpLUT.ProjectSuccess

/-! Ordered byte evidence through one compact coefficient reduction. The first action clears the local polynomial. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Runs Stable WordAt)

variable {p : Column} {h : Heap} {u : ByteMemory} {m : Bytes}

private theorem leading (ok : p.Good) (data : Data p u) (st : Stable h u m) :
    Runs p.toLane h m p.leading m := by
  have range : p.Apart p.ring 7008 := by
    have r := data.tables.range
    change p.Apart p.ring (MulStage.residue p.L+8*p.L) at r
    rw [ok.shape] at r
    exact r
  have align : p.ring % 8 = 0 := data.tables.ring.ring
  have small := (ok.q 0 (by decide)).2.trans (show 2^31 < B by decide)
  have a := ok.wt 0 (by decide)
  have b : p.weightPre 0 < B :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<p.modulus 0)).mpr
      (by rw [Nat.mul_comm B]; exact Nat.mul_lt_mul_of_pos_right a (by decide))
  obtain ⟨x,y⟩ := data.scalars 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero] at x y
  exact (MulTail.table_read ok.ready st (by unfold Column.factors; omega) range
    (by unfold Column.factors; omega) (by unfold Column.factors; omega) (a.trans small) x).append
    (MulTail.table_read ok.ready st (by unfold Column.factors; omega) range
      (by unfold Column.factors; omega) (by unfold Column.factors; omega) b y)

end Projection
open Projection Replay LachesisReplayLink
open MulTail (Runs Stable)

theorem reduction_memory {p : Column} {h : Heap} {u : ByteMemory} {m : Bytes}
    (ok : p.Good) (data : Projection.Data p u) (st : Stable h u m) :
    ∃ t, Runs p.toLane h m p.events t ∧ Stable h u t := by
  have sz : 128 ≤ MulTail.capacity p.L := by rw [ok.shape]; decide
  obtain ⟨s,clear,inter,zero,_⟩ := stage_zeroed (p := p.toLane) st sz
  have load := Projection.leading ok data inter
  obtain ⟨t,proj,next,src⟩ := projection_memory ok data inter (fun z _ hz => by
    have h := zero z hz
    rw [Nat.zero_add] at h; exact h)
  obtain ⟨v,run,out,_⟩ := stage_memory (projection_good ok) data.tables next src
  exact ⟨v,(clear.append load).append (proj.append run),out⟩

theorem reduction_size {p : Column} (ok : p.Good) : p.events.length = 2146 := by
  have before : p.before.length = 130 := by rfl
  have h4 : p.work.L=4 := ok.shape
  rw [Column.events,List.length_append,before,List.length_append,projection_length,
    stage_length (Or.inl h4),ite_eq_left h4]

#print axioms reduction_memory
#print axioms reduction_size
end ExpLUT

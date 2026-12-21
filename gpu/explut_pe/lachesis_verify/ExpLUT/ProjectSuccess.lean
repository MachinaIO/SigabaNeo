import ExpLUT.ProjectMemory
import ExpLUT.ProjectRank
import ExpLUT.ProjectLoop

/-! From the weighted compact input at PC 147 through the last reduction, inverse transform, global stores and exit. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


end Projection
open Projection Replay LachesisReplayLink
open MulTail (Runs Stable Holds)
open Switch (bytes)

theorem projection_publish {p : Column} {h : Heap} {m : Bytes}
    (ok : p.Good) (data : Projection.Data p (snapshot h m)) (fresh : Fresh m)
    (zero : ∀ z, 64 ≤ z → z < 128 → Holds p.toLane m z 0)
    (room : CoveredBytes h p.base (bytes p.L)) :
    ∃ t, Runs p.toLane h m (p.trace ++ (p.work.events ++ p.work.next.trace)) t ∧ Fresh t ∧
      snapshot h t = p.work.next.result (snapshot h m) := by
  obtain ⟨s,run,mid,src⟩ := projection_memory ok data ⟨fresh,rfl⟩ zero
  have tables : MulStage.Tables p.work (snapshot h s) := by rw [mid.2]; exact data.tables
  obtain ⟨t,more,fr,image⟩ := stage_publish (projection_good ok) tables mid.1 src room
  rw [mid.2] at image
  exact ⟨t,run.append more,fr,image⟩

theorem projection_success {p : Column} {h : Heap} {m : Bytes} {f : Replay.Frame} {fuel : Nat}
    (ok : p.Good) (last : p.k=23) (data : Projection.Data p (snapshot h m))
    (fresh : Fresh m) (zero : ∀ z, 64 ≤ z → z < 128 → Holds p.toLane m z 0)
    (room : CoveredBytes h p.base (bytes p.L))
    (matched : (p.env h).code.drop 147 = program)
    (entry : f.pc = 147) (start : p.At (f.view (p.env h)) 0) (budget : 8672601 ≤ fuel) :
    ∃ n u, Checked.drive (p.accept h) (p.env h) (p.init h) (p.env h).code.toArray fuel f m =
        some ⟨u,n⟩ ∧ u.pc = (p.env h).code.length ∧ Fresh n ∧
        snapshot h n = p.work.next.result (snapshot h m) := by
  obtain ⟨n,mem,fr,image⟩ := projection_publish ok data fresh zero room
  have len : ((p.env h).code.take 147).length=147 := by
    change ((p.pre ++ MulTail.program p.L).take 147).length = _
    rw [List.length_take,List.length_append,ok.ready.size,ok.shape]
    change min 147 (3102+_) = _; omega
  obtain ⟨ranked,step,small,mask,tg,st,tail⟩ := projection_rank len
  rw [← matched,List.take_append_drop] at mask
  have cert := projection_final (e := {p.env h with code := Projection.mask}) ok last tg st tail start
  have path := segmentCert cert (by rw [show (f.view (p.env h)).pc = 147 from entry]) rfl (by
    intro a ha
    have backed := mem.backed a ha
    cases a <;> exact backed)
  have sh : p.work.L=4 := ok.shape
  have cost : (p.trace ++ (p.work.events ++ p.work.next.trace)).length * 3100 + potential f.pc < fuel := by
    rw [entry,List.length_append,List.length_append,projection_length,
      stage_length (Or.inl sh),mul_length (p := p.work.next) (Or.inl sh),
      ite_eq_left sh,ite_eq_left (show p.work.next.L=4 from sh)]
    omega
  obtain ⟨u,run,exit⟩ := progress_checked_tail (e := p.env h) (f := f) (accept := p.accept h)
    (fuel := fuel) mask ranked step rfl path cost mem.publish
  exact ⟨n,u,run,exit,fr,image⟩

#print axioms projection_publish
#print axioms projection_success
end ExpLUT

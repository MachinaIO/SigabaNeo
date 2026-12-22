import ExpLUT.MulSmallMemory
import ExpLUT.MulLargeMemory
import ExpLUT.MulStageLength

/-! Ordered checker execution of the final peMul update and publication. The input cut is at the first local copy after digit conversion, in the original decoded register state. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


end MulStage
open MulStage Replay LachesisReplayLink
open MulTail (Runs Stable Saved Resident)
open Switch (bytes)

theorem stage_memory {p : MulUpdate} {h : Heap} {u : ByteMemory} {m : Bytes}
    (ok : p.Good) (data : Tables p u) (st : Stable h u m) (input : Source p m) :
    ∃ t, Runs p.toLane h m p.events t ∧ Stable h u t ∧ (p.L=7 → Saved p.next t) := by
  obtain ⟨s,run,mid,acc,spec⟩ := stage_spectrum ok data.ring st input
  rw [MulUpdate.events,← List.append_assoc (Switch.unroll Switch.clearAt _ _),← List.append_assoc,
    MulUpdate.point]
  rcases ok.ready.shape with h4|h7
  · rw [ite_eq_left h4]
    exact ⟨s,run.append (stage_small_memory ok h4 data mid spec),mid,fun h => by omega⟩
  · rw [ite_eq_right (by omega)]
    obtain ⟨t,pass,last,row⟩ := stage_large_memory ok h7 data mid acc spec
    exact ⟨t,run.append pass,last,fun _ => row⟩

theorem stage_publish {p : MulUpdate} {h : Heap} {m : Bytes}
    (ok : p.Good) (data : Tables p (snapshot h m)) (fresh : Fresh m) (input : Source p m)
    (room : CoveredBytes h p.base (bytes p.L)) :
    ∃ t, Runs p.toLane h m (p.events ++ p.next.trace) t ∧ Fresh t ∧
      snapshot h t = p.next.result (snapshot h m) := by
  obtain ⟨s,run,mid,acc⟩ := stage_memory ok data (show Stable h (snapshot h m) m from ⟨fresh,rfl⟩) input
  have eligible : p.next.Eligible h (snapshot h s) := by
    rw [mid.2]
    have r := data.ring
    exact ⟨stage_ready ok,⟨r.ring,r.ringApart,r.modulus,r.root,r.shoup⟩,data.aligned,room⟩
  obtain ⟨t,tail,final,image⟩ := mul_memory eligible mid.1 acc
  rw [mid.2] at image
  exact ⟨t,run.append ⟨tail.backed,tail.publish⟩,final,image⟩

theorem stage_success {p : MulUpdate} {h : Heap} {m : Bytes} {f : Replay.Frame} {fuel : Nat}
    (ok : p.Good) (last : p.k+1=6*p.L) (data : Tables p (snapshot h m))
    (fresh : Fresh m) (input : Source p m) (room : CoveredBytes h p.base (bytes p.L))
    (matched : p.pre = p.pre.take (startPC p.L) ++ stage p.L)
    (entry : f.pc = startPC p.L) (start : p.Start (f.view (p.env h))) (budget : 9650001 ≤ fuel) :
    ∃ n u, Checked.drive (p.accept h) (p.env h) (p.init h) (p.env h).code.toArray fuel f m =
        some ⟨u,n⟩ ∧ u.pc = (p.env h).code.length ∧ Fresh n ∧
        snapshot h n = p.next.result (snapshot h m) := by
  obtain ⟨n,mem,fr,image⟩ := stage_publish ok data fresh input room
  have shape := ok.ready.shape
  have size := ok.ready.size
  have len : (p.pre.take (startPC p.L)).length = startPC p.L := by
    rw [List.length_take,size]
    rcases shape with a|a <;> rw [a] <;> rfl
  obtain ⟨ranked,step,small,masked,tg,tail⟩ := stage_rank shape len
  have mask : Checked.Mask (p.env h).code (MulStage.mask p.L) := by
    change Checked.Mask (p.pre ++ MulTail.program p.L) _
    rw [matched]
    exact masked
  have cert := stage_final (e := {p.env h with code := MulStage.mask p.L}) ok last tg tail start
  have path := segmentCert cert (by rw [show (f.view (p.env h)).pc = startPC p.L from entry]) rfl (by
    intro a ha
    have backed := mem.backed a ha
    cases a <;> exact backed)
  have length := stage_length (p := p) shape
  have back := mul_length (p := p.next) shape
  have cost : (p.events ++ p.next.trace).length * 2500 + potential p.L f.pc < fuel := by
    rw [entry,List.length_append,length,back,show p.next.L=p.L by rfl]
    split <;> omega
  obtain ⟨u,run,exit⟩ := progress_checked_tail (e := p.env h) (f := f) (accept := p.accept h)
    (fuel := fuel) mask ranked step rfl path cost mem.publish
  exact ⟨n,u,run,exit,fr,image⟩

#print axioms stage_memory
#print axioms stage_publish
#print axioms stage_success
end ExpLUT

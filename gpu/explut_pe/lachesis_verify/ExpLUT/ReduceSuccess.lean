import ExpLUT.SeedRank
import ExpLUT.SeedEntry
import ExpLUT.SeedMemory
import ExpLUT.ReduceLoop
import ExpLUT.ReduceMemory
import ExpLUT.ReduceRank

/-! Publication and checked execution for all 24 reductions. The sequence relation fixes the entire previous frequency accumulator at every step. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Runs Stable)

variable {a : Nat → Column} {k n : Nat} {h : Heap} {u : ByteMemory} {m : Bytes}

private theorem publish (seq : Sequence a) (data : ∀ j < 24, Data (a j) u)
    (room : CoveredBytes h (a 23).base (bytes (a 23).L)) (st : Stable h u m) (len : k+n=23) :
    ∃ t, Runs (a k).toLane h m (rounds4 a k n) t ∧ Fresh t ∧
      snapshot h t = (a 23).work.next.result u := by
  induction n generalizing k m with
  | zero =>
    rw [Nat.add_zero] at len; subst k
    have ok := (seq.valid 23 (by decide)).1
    have input := data 23 (by decide)
    obtain ⟨s,run,mid⟩ := reduction_memory ok input st
    have valid : (a 23).work.next.Eligible h (snapshot h s) := by
      rw [mid.2]
      have r := input.tables.ring
      exact ⟨stage_ready (projection_good ok),⟨r.ring,r.ringApart,r.modulus,r.root,r.shoup⟩,
        input.tables.aligned,room⟩
    have small : (a 23).work.next.L=4 := ok.shape
    obtain ⟨t,tail,fresh,image⟩ := mul_memory valid mid.1 (fun eq => by omega)
    rw [mid.2] at image
    exact ⟨t,run.append ⟨tail.backed,tail.publish⟩,fresh,image⟩
  | succ n ih =>
    obtain ⟨s,run,mid⟩ := reduction_memory (seq.valid k (by omega)).1 (data _ (by omega)) st
    obtain ⟨t,more,fresh,image⟩ := ih (k := k+1) mid (by omega)
    rw [seq.next _ (by omega)] at more
    exact ⟨t,run.append ⟨more.backed,more.publish⟩,fresh,image⟩

private theorem length4 (seq : Sequence a) (len : k+n=23) :
    (rounds4 a k n).length = (n+1)*2146+780 := by
  induction n generalizing k with
  | zero =>
    have ok := (seq.valid k (by omega)).1
    have small : (a k).work.next.L=4 := ok.shape
    rw [rounds4,List.length_append,reduction_size ok,mul_length (Or.inl small),ite_eq_left small]
  | succ n ih =>
    rw [rounds4,List.length_append,reduction_size (seq.valid k (by omega)).1,ih (by omega)]
    omega

end Projection
open Projection Replay LachesisReplayLink

theorem reduction_success {a : Nat → Column} {h : Heap} {m : Bytes} {f : Replay.Frame} {fuel : Nat}
    (seq : Sequence a) (data : ∀ j < 24, Projection.Data (a j) (snapshot h m))
    (fresh : Fresh m) (room : CoveredBytes h (a 23).base (Switch.bytes (a 23).L))
    (matched : ((a 0).env h).code.drop 115 = reduction)
    (entry : f.pc = 115) (start : (a 0).Initial (f.view ((a 0).env h))) (budget : 9500000 ≤ fuel) :
    ∃ n u, Checked.drive ((a 0).accept h) ((a 0).env h) ((a 0).init h) ((a 0).env h).code.toArray fuel f m =
        some ⟨u,n⟩ ∧ u.pc = ((a 0).env h).code.length ∧ Fresh n ∧
        snapshot h n = (a 23).work.next.result (snapshot h m) := by
  obtain ⟨n,mem,fr,image⟩ := Projection.publish (k := 0) (n := 23) seq data room ⟨fresh,rfl⟩ rfl
  have ok := (seq.valid 0 (by decide)).1
  have len : (((a 0).env h).code.take 115).length=115 := by
    change (((a 0).pre ++ MulTail.program (a 0).L).take 115).length = _
    rw [List.length_take,List.length_append,ok.ready.size,ok.shape]
    change min 115 (3102+_) = _; omega
  obtain ⟨ranked,step,small,mask,tg⟩ := reduction_rank len
  rw [← matched,List.take_append_drop] at mask
  have cert := reduction_loop (e := {(a 0).env h with code := reductionMask}) (n := 23) seq tg rfl start
  have path := segmentCert cert (by rw [show (f.view ((a 0).env h)).pc = 115 from entry]) rfl (by
    intro a ha
    have backed := mem.backed a ha
    cases a <;> exact backed)
  have cost : (rounds4 a 0 23).length * 181 + rank4 f.pc < fuel := by
    rw [entry,Projection.length4 seq rfl]; omega
  obtain ⟨u,run,exit⟩ := progress_checked_tail (e := (a 0).env h) (f := f) (accept := (a 0).accept h)
    (fuel := fuel) mask ranked step rfl path cost mem.publish
  exact ⟨n,u,run,exit,fr,image⟩

theorem seed_success {a : Nat → Column} {h : Heap} {m : Bytes} {f : Replay.Frame} {fuel : Nat}
    (seq : Sequence a) (data : ∀ j < 24, Projection.Data (a j) (snapshot h m))
    (old : (a 0).acc = fun _ _ => 0) (fresh : Fresh m) (room : CoveredBytes h (a 23).base (Switch.bytes (a 23).L))
    (matched : ((a 0).env h).code.drop 39 = start4)
    (entry : f.pc = 39) (start : (a 0).Entry (f.view ((a 0).env h))) (budget : 9600000 ≤ fuel) :
    ∃ n u, Checked.drive ((a 0).accept h) ((a 0).env h) ((a 0).init h) ((a 0).env h).code.toArray fuel f m =
        some ⟨u,n⟩ ∧ u.pc = ((a 0).env h).code.length ∧ Fresh n ∧
        snapshot h n = (a 23).work.next.result (snapshot h m) := by

  have ok := (seq.valid 0 (by decide)).1
  obtain ⟨s,seed,mid⟩ := seed_memory ok (data 0 (by decide)) ⟨fresh,rfl⟩
  obtain ⟨n,rest,fr,image⟩ := Projection.publish (k := 0) (n := 23) seq data room mid rfl
  have mem := seed.append rest
  have len : (((a 0).env h).code.take 39).length=39 := by
    change (((a 0).pre ++ MulTail.program (a 0).L).take 39).length = _
    rw [List.length_take,List.length_append,ok.ready.size,ok.shape]
    change min 39 (3102+_) = _; omega
  obtain ⟨ranked,step,small,mask,dest,tg⟩ := seed_rank len
  rw [← matched,List.take_append_drop] at mask
  have cert := seed_loop (e := {(a 0).env h with code := mask4}) seq old dest tg start
  have path := segmentCert cert (by rw [show (f.view ((a 0).env h)).pc = 39 from entry]) rfl (by
    intro a ha
    have backed := mem.backed a ha
    cases a <;> exact backed)
  have cost : ((a 0).seed ++ rounds4 a 0 23).length * 181 + fuel4 f.pc < fuel := by
    rw [entry,List.length_append,show (a 0).seed.length=193 by rfl,Projection.length4 seq rfl]; omega
  obtain ⟨u,run,exit⟩ := progress_checked_tail (e := (a 0).env h) (f := f) (accept := (a 0).accept h)
    (fuel := fuel) mask ranked step rfl path cost mem.publish
  exact ⟨n,u,run,exit,fr,image⟩

#print axioms seed_success
#print axioms reduction_success
end ExpLUT

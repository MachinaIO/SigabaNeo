import ExpLUT.MulTable
import ExpLUT.MulFwdMemory

/-! Seven-limb private traffic. The input sum starts at word 238 and the copied spectrum at word 686. Every actual local load is justified at its position in the ordered trace. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Runs Stable Holds)
open Point (read7 old7 reads7 writes7 new7 source7)

def Rows (p : MulUpdate) (m : Bytes) (k : Nat) :=
  Block p.toLane m 238 112 p.input ∧ Block p.toLane m 686 224 p.spectrum ∧
  ∀ i < 224, Holds p.toLane m i (if i < k then p.next.input i else 0)

variable {p : MulUpdate} {h : Heap} {u : ByteMemory} {m : Bytes} {j i n : Nat}

private theorem initRows (ok : p.Good) (h7 : p.L=7) (st : Stable h u m)
    (acc : Carry p m) (row : Block p.toLane m 0 (words p.L) p.spectrum) :
    ∃ t, Runs p.toLane h m (copy p.spectrum 5488 224 ++ unroll Switch.clearAt 0 224) t ∧
      Stable h u t ∧ Rows p t 0 := by
  have old := acc h7
  unfold MulTail.Saved at old
  rw [h7] at old row
  obtain ⟨r,run,mid,buf,away⟩ := stage_copied (a := 686) st row
    (by rw [h7]; decide) (fun i => (stage_bounds ok i).2)
  obtain ⟨t,endRun,last,z,f⟩ := stage_zeroed (p := p.toLane) (N := 224) mid (by rw [h7]; decide)
  refine ⟨t,run.append endRun,last,?_,?_,?_⟩
  · intro i hi
    exact f _ _ (by omega) (away _ _ (by omega) (old i hi))
  · intro i hi
    exact f _ _ (by omega) (buf i hi)
  · intro i hi
    have q := z i hi
    simpa using q

def middle (p : MulUpdate) (j i : Nat) := if i=0 then Point.firstAccess Point.layout7 (p.data7 j) (p.line j)
  else Point.followAccess Point.layout7 (p.data7 j) (p.line j) i

def entry (p : MulUpdate) (j i : Nat) := [read7 (old7 j) i (p.acc j i)] ++
  (middle p j i ++ [reads7 (p.line j) j i,writes7 (p.line j) j i])

private theorem update (ok : p.Good) (h7 : p.L=7) (data : Tables p u) (st : Stable h u m)
    (hj : j<7) (hi : i<16) (row : Rows p m (16*j+i)) :
    ∃ t, Runs p.toLane h m (entry p j i) t ∧ Stable h u t ∧ Rows p t (16*j+(i+1)) := by
  have hit : 16*j+i < 112 := by omega
  have a := row.1 _ hit
  have b := row.2.1 (16*j+i) (by omega)
  have ra := mul_private_read h (by rw [h7]; change 238+(16*j+i)<910; omega)
    (mul_bound ok.ready _).1 a
  have rb := mul_private_read h (by rw [h7]; change 686+(16*j+i)<910; omega)
    (stage_bounds ok _).2 b
  rw [MulTail.Lane.input,ite_eq_left (by omega),show (16*j+i)/16=j by omega,
    show (16*j+i)%16=i by omega] at ra
  rw [MulUpdate.spectrum,ite_eq_left (by omega),show (16*j+i)/16=j by omega,
    show (16*j+i)%16=i by omega] at rb
  have ea : address (old7 j) (8*i) = depot+8*(238+(16*j+i)) := by
    simp [old7,address,depot,ofInt]; omega
  have eb : address (source7 j) (8*i) = depot+8*(686+(16*j+i)) := by
    simp [source7,address,depot,ofInt]; omega
  have ec : address (new7 j) (8*i) = depot+8*(16*j+i) := by
    simp [new7,address,depot,ofInt]; omega
  have table : Runs p.toLane h m (middle p j i) m := by
    unfold middle
    split
    · have r := stage_table (j := j) ok data st (by omega)
      rw [spec,MulUpdate.dataAt,ite_eq_right (by omega : ¬p.L=4),ite_eq_right (by omega : ¬p.L=4)] at r
      exact r
    · have r := stage_rhs (j := j) ok data st (by omega) hi
      rw [spec,MulUpdate.dataAt,ite_eq_right (by omega : ¬p.L=4),ite_eq_right (by omega : ¬p.L=4)] at r
      exact r
  obtain ⟨t,write,last,put⟩ := mul_put (p := p.toLane) (i := 16*j+i) st
    (by rw [h7]; change 16*j+i<910; omega) (Point.updated (p.line j) i)
  refine ⟨t,?_,last,fun z hz => put.2 _ _ (by omega) (row.1 z hz),
    fun z hz => put.2 _ _ (by omega) (row.2.1 z hz),?_⟩
  · simp only [entry,read7,reads7,writes7,ea,eb,ec]
    exact ra.append (table.append (rb.append write))
  · intro z hz
    by_cases same : z=16*j+i
    · subst z
      rw [ite_eq_left (by omega),MulTail.Lane.input,ite_eq_left (by change 16*j+i<16*p.L; omega),
        show (16*j+i)/16=j by omega,show (16*j+i)%16=i by omega]
      exact put.1
    · simp only [show (z < 16*j+(i+1)) = (z < 16*j+i) by exact propext (by omega)]
      exact put.2 _ _ (by omega) (row.2.2 z hz)

private theorem more (ok : p.Good) (h7 : p.L=7) (data : Tables p u) (st : Stable h u m)
    (hj : j<7) (pos : 0 < i) (len : i+n=16) (row : Rows p m (16*j+i)) :
    ∃ t, Runs p.toLane h m (unroll (Point.stepEvents7 (p.data7 j) (p.line j) j) i n) t ∧
      Stable h u t ∧ Rows p t (16*(j+1)) := by
  induction n generalizing i m with
  | zero => rw [show 16*(j+1) = 16*j+i by omega]; exact ⟨m,Runs.nil _ _ _,st,row⟩
  | succ n ih =>
    obtain ⟨r,run,mid,next⟩ := update ok h7 data st hj (by omega) row
    obtain ⟨t,tail,last,out⟩ := ih mid (by omega) (by omega) next
    rw [entry,middle,ite_eq_right (by omega : ¬ i=0)] at run
    exact ⟨t,run.append tail,last,out⟩

private theorem many (ok : p.Good) (h7 : p.L=7) (data : Tables p u) (st : Stable h u m)
    (len : j+n=7) (row : Rows p m (16*j)) :
    ∃ t, Runs p.toLane h m (unroll p.point7 j n) t ∧ Stable h u t ∧ Rows p t 112 := by
  induction n generalizing j m with
  | zero => rw [show 16*j=112 by omega] at row; exact ⟨m,Runs.nil _ _ _,st,row⟩
  | succ n ih =>
    obtain ⟨r,run,mid,next⟩ := update (i := 0) ok h7 data st (j := j) (by omega) (by decide) row
    obtain ⟨t,tail,last,out⟩ := more (n := 15) ok h7 data mid (by omega) (by decide) rfl next
    obtain ⟨v,rest,final,result⟩ := ih last (by omega) out
    refine ⟨v,(Runs.append ?_ rest),final,result⟩
    simpa only [MulUpdate.point7,Point.events7,Point.headEvents7,entry,middle,ite_true,
      List.append_assoc,List.cons_append,List.nil_append] using run.append tail

end MulStage
open MulStage Replay LachesisReplayLink
open MulTail (Runs Stable Saved)
open Switch (words)

theorem stage_large_memory {p : MulUpdate} {h : Heap} {u : ByteMemory} {m : Bytes}
    (ok : p.Good) (h7 : p.L=7) (data : Tables p u) (st : Stable h u m)
    (acc : Carry p m) (row : Block p.toLane m 0 (words p.L) p.spectrum) :
    ∃ t, Runs p.toLane h m p.large t ∧ Stable h u t ∧ Saved p.next t := by
  obtain ⟨r,start,mid,first⟩ := MulStage.initRows ok h7 st acc row
  obtain ⟨s,points,last,out⟩ := MulStage.many (j := 0) (n := 7) ok h7 data mid rfl first
  have ready : Block p.toLane s 0 224 p.next.input := by
    intro i hi
    have v := out.2.2 i hi
    rw [Nat.zero_add]
    rw [show (if i < 112 then p.next.input i else 0) = p.next.input i by
      unfold MulTail.Lane.input
      rw [show p.next.L=7 from h7]; split_ifs <;> rfl] at v
    exact v
  obtain ⟨t,run,final,saved,_⟩ := stage_copied (a := 238) last ready (by rw [h7]; decide)
    (fun i => (mul_bound (stage_ready ok) i).1)
  refine ⟨t,?_,final,?_⟩
  · rw [MulUpdate.large,← List.append_assoc]
    exact start.append (points.append run)
  · intro i hi
    rw [show p.next.L=7 from h7] at hi ⊢
    have q := saved i (by omega)
    exact q

#print axioms stage_large_memory
end ExpLUT

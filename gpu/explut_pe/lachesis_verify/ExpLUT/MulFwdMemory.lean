import ExpLUT.MulFwdOrder
import ExpLUT.MulBlocks

/-! Ordered reads of the converted polynomial and publication of the forward spectrum inside the private depot. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Runs Walk Stable Resident Holds capacity)
open ProductNTT (Node)

def fSlot (L : Nat) := if L=4 then 256 else 462
def Buffer (p : MulUpdate) (m : Bytes) (k : Nat) :=
  Carry p m ∧ Block p.toLane m (fSlot p.L) (words p.L) p.converted ∧
    ∀ i < words p.L, Holds p.toLane m i (if i < k then p.spectrum i else 0)

variable {p : MulUpdate} {h : Heap} {u : ByteMemory} {m : Bytes} {j i n : Nat}

private theorem layout (ok : p.Good) :
    words p.L ≤ fSlot p.L ∧ fSlot p.L+words p.L ≤ capacity p.L ∧
    words p.L = 32*p.L ∧ p.L ≤ 7 ∧ fwdBase p.L = 8*fSlot p.L ∧
    (p.L=7 → words p.L ≤ MulTail.first p.L ∧ MulTail.first p.L+16*p.L ≤ fSlot p.L) := by
  rcases ok.ready.shape with h|h <;> rw [h] <;> decide

private theorem prepare (ok : p.Good) (st : Stable h u m) (input : Source p m) :
    ∃ t, Runs p.toLane h m (copy p.converted (fwdBase p.L) (words p.L) ++
      unroll Switch.clearAt 0 (words p.L)) t ∧ Stable h u t ∧ Buffer p t 0 := by
  have sz := layout ok
  rw [sz.2.2.2.2.1]
  obtain ⟨r,first,sr,buf,away⟩ := stage_copied st input.1 sz.2.1 (fun i => (stage_bounds ok i).1)
  obtain ⟨t,last,stable,z,f⟩ := stage_zeroed (p := p.toLane) (N := words p.L) sr (by omega)
  refine ⟨t,first.append last,stable,?_,?_,?_⟩
  · intro h7 i hi
    have := sz.2.2.2.2.2 h7
    exact f _ _ (by omega) (away _ _ (by omega) (input.2 h7 i hi))
  · exact fun i hi => f _ _ (by omega) (buf i hi)
  · intro i hi
    have q := z i hi
    simpa using q

private theorem reads (ok : p.Good) (st : Stable h u m) (hj : j < p.L)
    (row : Buffer p m (16*j)) (len : i+n = 16) :
    Walk p.toLane h u m (unroll (p.gatherAt j) i n) m := by
  induction n generalizing i with
  | zero => exact .nil st
  | succ n ih =>
    have sz := layout ok
    let a := (i+1)%16
    have less : a < 16 := Nat.mod_lt _ (by decide)
    have eq : address (p.params j).src (8*a) = depot+8*(fSlot p.L+(16*j+a)) := by
      simp [MulUpdate.params,address,ofInt,depot]
      rcases ok.ready.shape with hl|hl <;> simp [hl,fwdBase,fSlot] <;> omega
    have atSlot := row.2.1 (16*j+a) (by omega)
    have run := mul_private_read h (by omega) (stage_bounds ok _).1 atSlot
    rw [MulUpdate.converted,ite_eq_left (by omega),show (16*j+a)/16 = j by omega,
      show (16*j+a)%16 = a by omega] at run
    rw [unroll,MulUpdate.gatherAt,MulUpdate.touch,Node.events]
    unfold a at eq
    simp only [ProductNTT.access,ProductNTT.space,ProductNTT.specBase,ProductNTT.Params.atPtr,
      ProductNTT.disp,eq,List.cons_append,List.nil_append]
    exact .next st run (ih (by omega))

private theorem saveAll (ok : p.Good) (st : Stable h u m) (hj : j < p.L)
    (row : Buffer p m (16*j+i)) (len : i+n = 16) :
    ∃ t, Walk p.toLane h u m (unroll (p.saveAt j) i n) t ∧ Stable h u t ∧ Buffer p t (16*(j+1)) := by
  induction n generalizing i m with
  | zero =>
    rw [show 16*j+i = 16*(j+1) by omega] at row
    exact ⟨m,.nil st,st,row⟩
  | succ n ih =>
    have sz := layout ok
    have eq : address (p.params j).dst (8*i) = depot+8*(16*j+i) := by
      simp [MulUpdate.params,address,ofInt,depot]; omega
    obtain ⟨s,run,next,put⟩ := mul_put (p := p.toLane) (i := 16*j+i) st (by omega) ((p.line j).a.forward i)
    have step : Buffer p s (16*j+(i+1)) := by
      refine ⟨?_,fun a ha => put.2 _ _ (by omega) (row.2.1 a ha),?_⟩
      · intro h7 z hz
        have := sz.2.2.2.2.2 h7
        exact put.2 _ _ (by omega) (row.1 h7 z hz)
      intro a ha
      by_cases same : a = 16*j+i
      · subst a
        rw [ite_eq_left (by omega),MulUpdate.spectrum,ite_eq_left (by omega),
          show (16*j+i)/16 = j by omega,show (16*j+i)%16 = i by omega]
        exact put.1
      · simp only [show (a < 16*j+(i+1)) = (a < 16*j+i) by exact propext (by omega)]
        exact put.2 _ _ (by omega) (row.2.2 a ha)
    obtain ⟨t,walk,last,out⟩ := ih next step (by omega)
    rw [unroll,MulUpdate.saveAt]
    simp only [MulUpdate.touch,Node.events,eq,List.cons_append,List.nil_append]
    exact ⟨t,.next st run walk,last,out⟩

private theorem rounds (ok : p.Good) (data : Resident p.toLane u) (st : Stable h u m)
    (len : j+n = p.L) (row : Buffer p m (16*j)) :
    ∃ t, Runs p.toLane h m (unroll p.stageF j n) t ∧ Stable h u t ∧ Buffer p t (16*p.L) := by
  induction n generalizing j m with
  | zero =>
    rw [Nat.add_zero] at len
    subst j; exact ⟨m,Runs.nil _ _ _,st,row⟩
  | succ n ih =>
    have hj : j < p.L := by omega
    have first := reads ok st hj row (i := 0) (n := 16) rfl
    obtain ⟨s,write,next,step⟩ := saveAll ok st hj (i := 0) (n := 16) row rfl
    have run := stage_order ok data hj (first.append write)
    obtain ⟨t,more,last,out⟩ := ih next (by omega) step
    exact ⟨t,run.append more,last,out⟩

end MulStage
open MulStage Replay LachesisReplayLink
open MulTail (Runs Stable Resident)
open Switch (unroll words)

theorem stage_spectrum {p : MulUpdate} {h : Heap} {u : ByteMemory} {m : Bytes}
    (ok : p.Good) (data : Resident p.toLane u) (st : Stable h u m) (input : Source p m) :
    ∃ t, Runs p.toLane h m (MulStage.copy p.converted (fwdBase p.L) (words p.L) ++
      (unroll Switch.clearAt 0 (words p.L) ++ unroll p.stageF 0 p.L)) t ∧ Stable h u t ∧
      Carry p t ∧ Block p.toLane t 0 (words p.L) p.spectrum := by
  obtain ⟨r,begin,mid,ready⟩ := MulStage.prepare ok st input
  obtain ⟨t,run,last,out⟩ := MulStage.rounds ok data mid (j := 0) (n := p.L) (by omega) ready
  rw [← List.append_assoc]
  refine ⟨t,begin.append run,last,out.1,?_⟩
  intro i hi
  have v := out.2.2 i hi
  rw [show (if i < 16*p.L then p.spectrum i else 0) = p.spectrum i by
    unfold MulUpdate.spectrum; split_ifs <;> rfl] at v
  rwa [Nat.zero_add]

#print axioms stage_spectrum
end ExpLUT

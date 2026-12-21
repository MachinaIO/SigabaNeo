import ExpLUT.DigitPrepare

/-! Local second-array reads in register order, followed by DIF outputs and
a final read of every word, including the zero high half. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (unroll clearAt)

def Row (p : Lane) (m : Bytes) (n : Nat) :=
  (∀ i < words p.L, Holds p m i (if i < n then p.output i else 0)) ∧ CopiedWords p m (words p.L)

variable {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {j i k : Nat}

private theorem gather (ok : p.Ready) (st : Stable h u m) (hj : j < p.L)
    (saved : CopiedWords p m (words p.L)) (len : i+k = 16) :
    Walk p h u m (unroll (p.gatherAt j) i k) m := by
  induction k generalizing i with
  | zero => exact .nil st
  | succ k ih =>
    let z := shuffleIndex i
    have hz : z < 16 := by unfold z shuffleIndex; split <;> omega
    have eq : address (p.ptr j 9) (8*z) = depot+8*(words p.L+(16*j+z)) := by
      simp [Lane.ptr,address,ofInt,depot,Switch.depot,bytes,Switch.bytes,words,Switch.words]
      rcases ok.shape with hl|hl <;> omega
    have size : 16*j+z < words p.L := by unfold words Switch.words; omega
    have atSlot := saved _ size
    rw [Lane.reduced,ite_eq_left (by omega),show (16*j+z)/16 = j by omega,
      show (16*j+z)%16 = z by omega] at atSlot
    have good := digit_good ok hj
    have bound : p.val j z < B := (good.2.2.2.2 z hz).trans (by have := good.2.1; omega)
    have run := digit_private_read h (by omega) bound atSlot
    rw [unroll,Lane.gatherAt,Lane.touch,Node.events]
    simp only [base,disp,show shuffleIndex i = z by rfl,eq,List.cons_append,List.nil_append]
    exact .next st run (ih (by omega))

private theorem saveAll (st : Stable h u m) (hj : j < p.L)
    (row : Row p m (16*j+i)) (len : i+k = 16) (shape : p.L = 4 ∨ p.L = 7) :
    ∃ n, Walk p h u m (unroll (p.saveAt j) i k) n ∧ Stable h u n ∧ Row p n (16*(j+1)) := by
  induction k generalizing i m with
  | zero =>
    rw [show 16*j+i = 16*(j+1) by omega] at row
    exact ⟨m,.nil st,st,row⟩
  | succ k ih =>
    have eq : address (p.ptr j 7) (8*i) = depot+8*(16*j+i) := by
      simp [Lane.ptr,address,ofInt,depot,Switch.depot]
      rcases shape with h|h <;> omega
    have room : 16*j+i < 2*words p.L := by unfold words Switch.words; omega
    obtain ⟨s,run,next,put⟩ := digit_save (p := p) st room ((p.tower j).forward i)
    have step : Row p s (16*j+(i+1)) := by
      have saved : CopiedWords p s (words p.L) := by
        intro x hx
        apply put.2 _ _ _ (row.2 x hx)
        unfold words Switch.words; omega
      refine ⟨?_,saved⟩
      intro z hz
      by_cases he : 16*j+i = z
      · subst z
        rw [ite_eq_left (by omega),Lane.output,ite_eq_left (by omega),
          show (16*j+i)/16 = j by omega,show (16*j+i)%16 = i by omega]
        exact put.1
      apply put.2 _ _ he
      simp only [show (z < 16*j+(i+1)) ↔ (z < 16*j+i) by omega]
      exact row.1 z hz
    obtain ⟨n,tail,last,out⟩ := ih next step (by omega)
    refine ⟨n,?_,last,out⟩
    rw [unroll,Lane.saveAt,Lane.touch,Node.events]
    simp only [eq,List.cons_append,List.nil_append]
    exact .next st run tail

private theorem towerRuns (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hj : j < p.L) (row : Row p m (16*j)) :
    ∃ n, Runs p h m (p.roundAt j) n ∧ Stable h u n ∧ Row p n (16*(j+1)) := by
  have read := gather (i := 0) (k := 16) ok st hj row.2 rfl
  obtain ⟨n,save,last,out⟩ := saveAll (i := 0) (k := 16) st hj row rfl ok.shape
  exact ⟨n,digit_order ok data hj (read.append save),last,out⟩

private theorem allTowers (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (row : Row p m (16*j)) (len : j+k = p.L) :
    ∃ n, Runs p h m (unroll p.roundAt j k) n ∧ Stable h u n ∧ Row p n (16*p.L) := by
  induction k generalizing j m with
  | zero =>
    have : j = p.L := by omega
    subst j
    exact ⟨m,Runs.nil _ _ _,st,row⟩
  | succ k ih =>
    obtain ⟨s,head,ss,out⟩ := towerRuns ok data st (by omega) row
    obtain ⟨n,tail,last,all⟩ := ih ss out (by omega)
    exact ⟨n,head.append tail,last,all⟩

private theorem readAll (ok : p.Ready) (row : Row p m (16*p.L)) (len : i+k = words p.L) :
    Runs p h m (unroll p.readAt i k) m := by
  induction k generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ k ih =>
    have atSlot := row.1 i (by omega)
    have bound : p.output i < B := by
      unfold Lane.output
      split
      next h =>
        have good := digit_good ok (by omega : i/16 < p.L)
        exact ((switch_bounds good).2.1 false 4 (i%16)).trans (by have := good.2.1; omega)
      next => decide
    have eq : (if i < 16*p.L then p.output i else 0) = p.output i := by
      unfold Lane.output; split <;> rfl
    rw [eq] at atSlot
    exact (digit_private_read h (by omega) bound atSlot).append (ih (by omega))

end Digit
open Digit
open Switch (unroll)

theorem digit_private {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory}
    (ok : p.Ready) (data : Resident p u) (st : Stable h u m) :
    ∃ n, Runs p h m (p.prepare ++ unroll p.roundAt 0 p.L) n ∧
      Stable h u n ∧ Runs p h n (unroll p.readAt 0 (Digit.words p.L)) n := by
  obtain ⟨z,init,fresh,zeros,saved⟩ := digit_prepare ok data st
  have start : Row p z (16*0) := by
    refine ⟨?_,saved⟩
    intro i hi
    rw [ite_eq_right (by omega)]
    exact zeros i hi
  obtain ⟨n,run,last,out⟩ := allTowers (j := 0) (k := p.L) ok data fresh start (by omega)
  exact ⟨n,init.append run,last,readAll ok out (by omega)⟩

#print axioms digit_private
end ExpLUT

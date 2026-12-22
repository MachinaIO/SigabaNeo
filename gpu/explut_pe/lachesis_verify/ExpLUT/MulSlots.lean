import ExpLUT.MulOrder

/-! The private depot at loop exit. Keep the accumulator disjoint from the inverse buffer and track every cleared or overwritten word. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulTail
open ProductNTT
open Switch (Tower unroll Gives)


open Replay LachesisReplayLink
open Switch (depot words bytes)

def first (L : Nat) := if L = 4 then 128 else 238

def Saved (p : Lane) (m : Bytes) := ∀ i < 16*p.L, Holds p m (first p.L+i) (p.input i)
def Scratch (p : Lane) (m : Bytes) (k : Nat) :=
  Saved p m ∧ ∀ i < words p.L, Holds p m i (if i < k then p.output i else 0)

variable {p : Lane} {h : Heap} {u : ByteMemory} {m : Bytes} {i n j : Nat}

private theorem layout (ok : p.Ready) :
    words p.L ≤ first p.L ∧ first p.L+words p.L ≤ capacity p.L ∧
    words p.L = 32*p.L ∧ p.L ≤ 7 ∧ source p.L = 8*first p.L := by
  rcases ok.shape with h|h <;> rw [h] <;> decide

private theorem prepare (st : Stable h u m) (small : p.L=4) :
    ∃ t, Runs p h m (unroll p.spillAt 0 128) t ∧ Stable h u t ∧
      ∀ z < 128, Holds p t (128+z) (p.input z) := by
  suffices step : ∀ {k r : Nat} {m : Bytes}, Stable h u m → k+r=128 →
      (∀ z < k, Holds p m (128+z) (p.input z)) →
      ∃ t, Runs p h m (unroll p.spillAt k r) t ∧ Stable h u t ∧
        ∀ z < 128, Holds p t (128+z) (p.input z) by
    exact step (k := 0) (r := 128) st rfl (fun z hz => by omega)
  intro k r
  induction r generalizing k with
  | zero => intro m st len row; rw [Nat.add_zero] at len; subst k; exact ⟨m,Runs.nil _ _ _,st,row⟩
  | succ r ih =>
    intro m st len row
    obtain ⟨s,run,next,put⟩ := mul_put (p := p) (i := 128+k) st
      (by rw [small]; change 128+k < 384; omega) (p.input k)
    have saved : ∀ z < k+1, Holds p s (128+z) (p.input z) := by
      intro z hz
      by_cases eq : z = k
      · subst z; exact put.1
      · exact put.2 _ _ (by omega) (row z (by omega))
    obtain ⟨t,rest,final,out⟩ := ih next (by omega) saved
    rw [unroll,Lane.spillAt,show depot+1024+8*k = depot+8*(128+k) by omega]
    exact ⟨t,run.append rest,final,out⟩

private theorem zeroes (st : Stable h u m) (ok : p.Ready) (len : i+n=words p.L)
    (saved : Saved p m) (row : ∀ z < i, Holds p m z 0) :
    ∃ t, Runs p h m (unroll Switch.clearAt i n) t ∧ Stable h u t ∧ Scratch p t 0 := by
  induction n generalizing i m with
  | zero =>
    refine ⟨m,Runs.nil _ _ _,st,saved,?_⟩
    intro z hz
    simp only [Nat.not_lt_zero,ite_false]
    exact row z (by omega)
  | succ n ih =>
    have sz := layout ok
    obtain ⟨s,run,next,put⟩ := mul_clear (p := p) (i := i) st (by omega)
    have saved' : Saved p s := fun z hz => put.2 _ _ (by omega) (saved z hz)
    have row' : ∀ z < i+1, Holds p s z 0 := by
      intro z hz
      by_cases eq : z = i
      · subst z; exact put.1
      · exact put.2 _ _ (by omega) (row z (by omega))
    obtain ⟨t,rest,final,out⟩ := ih next (by omega) saved' row'
    exact ⟨t,run.append rest,final,out⟩

private theorem gather (ok : p.Ready) (st : Stable h u m) (hj : j < p.L)
    (row : Scratch p m (16*j)) (len : i+n = 16) :
    Walk p h u m (unroll (p.gatherAt j) i n) m := by
  induction n generalizing i with
  | zero => exact .nil st
  | succ n ih =>
    have sz := layout ok
    have less : order i < 16 := by unfold order; split_ifs <;> omega
    have eq : address (p.params j).src (8*order i) = depot+8*(first p.L+(16*j+order i)) := by
      simp [Lane.params,address,ofInt,depot]
      rcases ok.shape with hl|hl <;> simp [hl,source,first] <;> omega
    have atSlot := row.1 (16*j+order i) (by omega)
    have run := mul_private_read h (by omega) (mul_bound ok _).1 atSlot
    rw [Lane.input,ite_eq_left (by omega),show (16*j+order i)/16 = j by omega,
      show (16*j+order i)%16 = order i by omega] at run
    rw [unroll,Lane.gatherAt,Lane.touch,Node.events]
    simp only [ProductNTT.access,space,specBase,Params.atPtr,ProductNTT.disp,eq,
      List.cons_append,List.nil_append]
    exact .next st run (ih (by omega))

private theorem saveAll (ok : p.Ready) (st : Stable h u m) (hj : j < p.L)
    (row : Scratch p m (16*j+i)) (len : i+n = 16) :
    ∃ t, Walk p h u m (unroll (p.saveAt j) i n) t ∧ Stable h u t ∧ Scratch p t (16*(j+1)) := by
  induction n generalizing i m with
  | zero =>
    rw [show 16*j+i = 16*(j+1) by omega] at row
    exact ⟨m,.nil st,st,row⟩
  | succ n ih =>
    have sz := layout ok
    have eq : address (p.params j).dst (8*i) = depot+8*(16*j+i) := by
      simp [Lane.params,address,ofInt,depot]; omega
    obtain ⟨s,run,next,put⟩ := mul_put (p := p) (i := 16*j+i) st (by omega) (inverse (p.tower j) i)
    have step : Scratch p s (16*j+(i+1)) := by
      refine ⟨fun a ha => put.2 _ _ (by omega) (row.1 a ha),?_⟩
      intro a ha
      by_cases same : a = 16*j+i
      · subst a
        rw [ite_eq_left (by omega),Lane.output,ite_eq_left (by omega),
          show (16*j+i)/16 = j by omega,show (16*j+i)%16 = i by omega]
        exact put.1
      · simp only [show (a < 16*j+(i+1)) = (a < 16*j+i) by exact propext (by omega)]
        exact put.2 _ _ (by omega) (row.2 a ha)
    obtain ⟨t,walk,last,out⟩ := ih next step (by omega)
    rw [unroll,Lane.saveAt]
    simp only [Lane.touch,Node.events,eq,List.cons_append,List.nil_append]
    exact ⟨t,.next st run walk,last,out⟩

private theorem rounds (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (len : j+n = p.L) (row : Scratch p m (16*j)) :
    ∃ t, Runs p h m (unroll p.round j n) t ∧ Stable h u t ∧ Scratch p t (16*p.L) := by
  induction n generalizing j m with
  | zero =>
    rw [Nat.add_zero] at len
    subst j; exact ⟨m,Runs.nil _ _ _,st,row⟩
  | succ n ih =>
    have hj : j < p.L := by omega
    have first := gather ok st hj row (i := 0) (n := 16) rfl
    obtain ⟨s,write,next,step⟩ := saveAll ok st hj (i := 0) (n := 16) row rfl
    have run := mul_order ok data hj (first.append write)
    obtain ⟨t,more,last,out⟩ := ih next (by omega) step
    exact ⟨t,run.append more,last,out⟩

private theorem reload (ok : p.Ready) (h : Heap) (row : Scratch p m (16*p.L))
    (len : i+n = words p.L) : Runs p h m (unroll p.grabAt i n) m := by
  induction n generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ n ih =>
    have sz := layout ok
    have saved := row.2 i (by omega)
    rw [show (if i < 16*p.L then p.output i else 0) = p.output i by
      unfold Lane.output; split_ifs <;> rfl] at saved
    exact (mul_private_read h (by omega) (mul_bound ok i).2 saved).append (ih (by omega))

end MulTail
open MulTail Replay LachesisReplayLink
open Switch (unroll words)

theorem mul_private {p : Lane} {h : Heap} {u : ByteMemory} {m : Bytes}
    (ok : p.Ready) (data : Resident p u) (st : Stable h u m) (large : p.L=7 → Saved p m) :
    ∃ t, Runs p h m (p.initAt ++ (unroll Switch.clearAt 0 (words p.L) ++
      (unroll p.round 0 p.L ++ unroll p.grabAt 0 (words p.L)))) t ∧ Stable h u t := by
  have prep : ∃ r, Runs p h m p.initAt r ∧ Stable h u r ∧ Saved p r := by
    rcases ok.shape with small|big
    · obtain ⟨r,run,next,saved⟩ := MulTail.prepare st small
      rw [Lane.initAt,ite_eq_left small]
      refine ⟨r,run,next,?_⟩
      intro z hz
      rw [MulTail.first,ite_eq_left small]
      exact saved z (by omega)
    · rw [Lane.initAt,ite_eq_right (by omega)]
      exact ⟨m,Runs.nil _ _ _,st,large big⟩
  obtain ⟨r,start,next,row⟩ := prep
  obtain ⟨s,clr,middle,zero⟩ := MulTail.zeroes next ok (i := 0) (n := words p.L) (by omega) row (by simp)
  obtain ⟨t,inv,last,out⟩ := MulTail.rounds ok data middle (j := 0) (n := p.L) (by omega) zero
  have read := MulTail.reload ok h out (i := 0) (n := words p.L) (by omega)
  exact ⟨t,start.append (clr.append (inv.append read)),last⟩

#print axioms mul_private
end ExpLUT

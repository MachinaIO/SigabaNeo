import ExpLUT.MulWork

/-! Private byte frame for the iteration. A block names a contiguous slice of local words. Writes preserve every other local word as well as the global snapshot. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


open Replay LachesisReplayLink
open MulTail (Runs Stable Holds capacity)

def Block (p : MulTail.Lane) (m : Bytes) (a n : Nat) (x : Nat → Nat) :=
  ∀ i < n, Holds p m (a+i) (x i)

def Outside (p : MulTail.Lane) (m n : Bytes) (a b : Nat) :=
  ∀ i v, (i < a ∨ a+b ≤ i) → Holds p m i v → Holds p n i v

def Carry (p : MulUpdate) (m : Bytes) :=
  p.L=7 → MulTail.Saved p.toLane m

def Source (p : MulUpdate) (m : Bytes) :=
  Block p.toLane m 0 (words p.L) p.converted ∧ Carry p m

variable {p : MulTail.Lane} {h : Heap} {u : ByteMemory} {m : Bytes} {a i n N : Nat} {x : Nat → Nat}

private theorem gatherAll (h : Heap) (data : Block p m 0 N x) (len : i+n=N)
    (size : N ≤ capacity p.L) (bound : ∀ i, x i < B) :
    Runs p h m (unroll (gather x) i n) m := by
  induction n generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ n ih =>
    have slot := data i (by omega)
    rw [Nat.zero_add] at slot
    exact (mul_private_read h (by omega) (bound i) slot).append (ih (by omega))

private theorem fill (st : Stable h u m) (len : i+n=N) (_size : a+N ≤ capacity p.L)
    (old : Block p m a i x) (xs : Nat → List Access)
    (writes : ∀ m : Bytes, Stable h u m → ∀ z < N, ∃ t, Runs p h m (xs z) t ∧ Stable h u t ∧
      MulTail.Put p m t (a+z) (x z)) :
    ∃ t, Runs p h m (unroll xs i n) t ∧ Stable h u t ∧ Block p t a N x ∧ Outside p m t a N := by
  induction n generalizing m i with
  | zero =>
    rw [Nat.add_zero] at len; subst i
    exact ⟨m,Runs.nil _ _ _,st,old,fun _ _ _ prev => prev⟩
  | succ n ih =>
    obtain ⟨s,run,next,put⟩ := writes m st i (by omega)
    have data : Block p s a (i+1) x := by
      intro z hz
      by_cases eq : z=i
      · subst z; exact put.1
      · exact put.2 _ _ (by omega) (old z (by omega))
    obtain ⟨t,more,out,last,frame⟩ := ih next (by omega) data
    refine ⟨t,run.append more,out,last,?_⟩
    intro z v away prev
    exact frame z v away (put.2 _ _ (by omega) prev)

end MulStage
open MulStage Replay LachesisReplayLink
open MulTail (Runs Stable Holds capacity)
open Switch (words unroll depot)

theorem stage_copied {p : MulTail.Lane} {h : Heap} {u : ByteMemory} {m : Bytes}
    {a N : Nat} {x : Nat → Nat} (st : Stable h u m) (data : Block p m 0 N x)
    (size : a+N ≤ capacity p.L) (bound : ∀ i, x i < B) :
    ∃ t, Runs p h m (MulStage.copy x (8*a) N) t ∧ Stable h u t ∧ Block p t a N x ∧
      Outside p m t a N := by
  have loads := MulStage.gatherAll h data (i := 0) (n := N) (by omega) (by omega) bound
  have step := MulStage.fill (p := p) (x := x) (i := 0) (n := N) st (by omega) size
    (by intro i hi; omega) (stash x (8*a))
  have writes : ∀ m : Bytes, Stable h u m → ∀ z < N, ∃ t,
      Runs p h m (stash x (8*a) z) t ∧ Stable h u t ∧ MulTail.Put p m t (a+z) (x z) := by
    intro m next z hz
    rw [stash,show depot+8*a+8*z=depot+8*(a+z) by omega]
    exact mul_put next (by omega) _
  obtain ⟨t,run,next,v,f⟩ := step writes
  exact ⟨t,loads.append run,next,v,f⟩

theorem stage_zeroed {p : MulTail.Lane} {h : Heap} {u : ByteMemory} {m : Bytes}
    {N : Nat} (st : Stable h u m) (size : N ≤ capacity p.L) :
    ∃ t, Runs p h m (unroll Switch.clearAt 0 N) t ∧ Stable h u t ∧
      Block p t 0 N (fun _ => 0) ∧ Outside p m t 0 N := by
  refine MulStage.fill (a := 0) (i := 0) st (by omega) (by omega) (by intro i hi; omega) _ ?_
  intro m next z hz
  rw [Nat.zero_add]
  exact mul_clear next (by omega)

#print axioms stage_copied
#print axioms stage_zeroed
end ExpLUT

import ExpLUT.FlowFactorDiagonal

/-! Cost and access safety of the complete normalization suffix on both dense profiles. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_pivots (f : Factor) (x : File) (w i steps fuel : Nat)
    (h : Fixed f x) (pos : x 1451 = i) (remain : i+steps+1 = frows f.wide)
    (hb : steps*23500 + 23500 ≤ fuel) :
    f.cost 1952 x w fuel := by
  have upper := f.maximum
  induction steps generalizing x i fuel with
  | zero =>
    refine factor_sweep f x w i 100 _ h (by omega) pos (by omega) ?_
    intro y hy hp
    unfold Factor.cost
    fcput (i+1)
    · fcindex
    fcput 0
    · finfer
    fcno
    refine Factor.state_end _ _ ?_ (by decide)
    fcfixed hy
  | succ k ih =>
    rw [Nat.add_mul,one_mul] at hb
    have pass : ∀ t : Nat, t+23500+23500 ≤ fuel → 23400+(t+23600) ≤ fuel := by
      intro t h
      rw [Nat.add_left_comm]
      simpa only [Nat.add_assoc, Nat.reduceAdd] using h
    refine factor_sweep f x w i (k*23500+23600) _ h (by omega) pos (pass _ hb) ?_
    intro y hy hp
    unfold Factor.cost
    fcput (i+1)
    · fcindex
    fcput 1
    · finfer
    fcyes
    have enough : ∀ t : Nat, t+23500 ≤ t+23600-4 := by intro; omega
    refine ih _ (i+1) _ ?_ ?_ (by omega) ?_
    · fcfixed hy
    · simp [put]
    · simp only [Nat.sub_sub,Nat.reduceAdd]
      exact enough _

/-- Slot-local diagonal processing after a successful factorization. -/
theorem factor_finish (f : Factor) (x : File) (w fuel : Nat)
    (h : Fixed f x) (hb : 3000000 ≤ fuel) : f.cost 1950 x w fuel := by
  unfold Factor.cost
  fcput 0
  · rfl
  fcput 0
  · simp [value,put,AluOp.apply]
  have lo := f.minimum
  have hi := f.maximum
  refine factor_pivots f _ w 0 (frows f.wide - 1) _ ?_ ?_ (by omega) (by fcbudget)
  · fcfixed h
  · simp [put]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_pivots
#print axioms Flow.factor_finish
end ExpLUT

import ExpLUT.FlowFactorPivotRow

/-! Bounded traversal of the trailing submatrix. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_trailing (f : Factor) (x : File) (w i j steps b fuel : Nat)
    (h : Fixed f x) (hi : i < frows f.wide) (ij : i < j)
    (pi : x 730 = i) (pj : x 1012 = j)
    (cnt : j+1+steps = frows f.wide)
    (hb : steps*90000+90000+b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 725 = i+1 → f.cost 1928 y w b) :
    f.cost 1387 x w fuel := by
  have upper := f.maximum
  induction steps generalizing x j fuel with
  | zero =>
    refine factor_update_row f x w i j (10+b) _ h hi (by omega) ij pi pj (by omega) ?_
    intro y hy yi yj
    unfold Factor.cost
    fcput (i+1)
    · fcindex
    fcput (j+1)
    · fcindex
    fcput 0
    · finfer
    fcno
    apply Safe.more (b:=b)
    · apply tail
      · fcfixed hy
      · simp [put]
    · fcbudget
  | succ r ih =>
    rw [Nat.add_mul, one_mul] at hb
    have pass : ∀ t : Nat, t+90000+90000+b ≤ fuel → 80000+(t+90010+b) ≤ fuel := by
      intros; omega
    refine factor_update_row f x w i j (r*90000+90010+b) _ h hi (by omega) ij pi pj (pass _ hb) ?_
    intro y hy yi yj
    unfold Factor.cost
    fcput (i+1)
    · fcindex
    fcput (j+1)
    · fcindex
    fcput 1
    · finfer
    fcyes
    refine ih _ (j+1) _ ?_ (by omega) ?_ ?_ (by omega) ?_
    · fcfixed hy
    · simpa [put] using yi
    · simp [put]
    · generalize r*90000 = t
      fcbudget

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_trailing
end ExpLUT

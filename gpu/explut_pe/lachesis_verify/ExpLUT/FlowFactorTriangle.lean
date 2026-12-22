import ExpLUT.FlowFactorSchur

/-! The triangular inner loop of the rank-one update. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

/-- For each new row the inclusive upper limit is its own index. -/
theorem factor_triangle (f : Factor) (x : File) (w i j k steps b fuel : Nat)
    (h : Fixed f x) (hi : i < frows f.wide) (hj : j < frows f.wide)
    (pi : x 730 = i) (pj : x 1012 = j) (pk : x 1097 = k)
    (cnt : k+steps = j)
    (hb : steps*600+600+b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 730 = i → y 1012 = j → f.cost 1924 y w b) :
    f.cost 1482 x w fuel := by
  have upper := f.maximum
  induction steps generalizing x k fuel with
  | zero =>
    refine factor_product f x w i j k (10+b) _ h hi hj (by omega) pi pj pk (by omega) ?_
    intro y hy yi yj yk
    unfold Factor.cost
    fcput (k+1)
    · fcindex
    fcput 0
    · simp [value,put,yj,AluOp.apply,Cmp.on,Cmp.test]; omega
    fcno
    apply Safe.more (b:=b)
    · apply tail
      · fcfixed hy
      · simpa [put] using yi
      · simpa [put] using yj
    · fcbudget
  | succ r ih =>
    rw [Nat.add_mul, one_mul] at hb
    refine factor_product f x w i j k (r*600+610+b) _ h hi hj (by omega) pi pj pk (by omega) ?_
    intro y hy yi yj yk
    unfold Factor.cost
    fcput (k+1)
    · fcindex
    fcput 1
    · simp [value,put,yj,AluOp.apply,Cmp.on,Cmp.test]; omega
    fcyes
    refine ih _ (k+1) _ ?_ ?_ ?_ ?_ (by omega) (by fcbudget)
    · fcfixed hy
    · simpa [put] using yi
    · simpa [put] using yj
    · simp [put]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_triangle
end ExpLUT

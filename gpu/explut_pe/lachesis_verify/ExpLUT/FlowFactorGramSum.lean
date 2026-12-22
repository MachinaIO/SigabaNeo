import ExpLUT.FlowFactorGramInput

/-! The full reduction over each pair of rectangular rows. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_gram_sum (f : Factor) (x : File) (w i j k steps b fuel : Nat)
    (h : GramVars f x) (hi : i < frows f.wide) (hj : j < frows f.wide)
    (pi : x 286 = i) (pj : x 287 = j) (pk : x 288 = k)
    (cnt : k+1+steps = fcolumns f.wide)
    (hb : steps*410+410+b ≤ fuel)
    (tail : ∀ y, GramVars f y → y 286 = i → y 287 = j → f.cost 797 y w b) :
    f.cost 396 x w fuel := by
  have upper := f.columns.2
  induction steps generalizing x k fuel with
  | zero =>
    refine factor_trap_pair f x w i j k (10+b) _ h hi hj (by omega) pi pj pk (by omega) ?_
    intro y hy yi yj yk
    unfold Factor.cost
    fcput (k+1)
    · fcindex
    fcput 0
    · finfer
    fcno
    apply Safe.more (b:=b)
    · apply tail
      · fcgram hy
      · simpa [put] using yi
      · simpa [put] using yj
    · fcbudget
  | succ r ih =>
    rw [Nat.add_mul,one_mul] at hb
    refine factor_trap_pair f x w i j k (r*410+420+b) _ h hi hj (by omega) pi pj pk (by omega) ?_
    intro y hy yi yj yk
    unfold Factor.cost
    fcput (k+1)
    · fcindex
    fcput 1
    · finfer
    fcyes
    refine ih _ (k+1) _ ?_ ?_ ?_ ?_ (by omega) (by fcbudget)
    · fcgram hy
    · simpa [put] using yi
    · simpa [put] using yj
    · simp [put]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_gram_sum
end ExpLUT

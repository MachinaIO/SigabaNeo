import ExpLUT.FlowFactorGramRow
import ExpLUT.FlowFactorDecompose

/-! Induction over all rows, then the verified pivot traversal. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

private theorem gram_price (k fuel : Nat)
    (h : 1300000*(k+1)+2101300000 ≤ fuel) :
    1200000+(10+(1300000*k+2101300000)) ≤ fuel := by
  rw [Nat.mul_succ, Nat.add_assoc] at h
  rw [Nat.add_left_comm 10, Nat.add_left_comm 1200000]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl (1300000*k))
    (by decide : 1200000+(10+2101300000) ≤ 1300000+2101300000)) h

private theorem gram_next (f : Factor) (y : File) (w i r b : Nat)
    (hy : GramVars f y) (yi : y 286 = i)
    (cnt : i+1+(r+1) = frows f.wide)
    (next : ∀ z, GramVars f z → z 286 = i+1 → f.cost 386 z w b) :
    f.cost 953 y w (10+b) := by
  have upper := f.maximum
  unfold Factor.cost
  fcput (i+1)
  · fcindex
  fcput 1
  · finfer
  fcyes
  apply Safe.more (b:=b)
  · apply next
    · fcgram hy
    · simp [put]
  · fcbudget

/-- Initializing the whole lower matrix before in-place factorization. -/
theorem factor_gram (f : Factor) (x : File) (w i steps fuel : Nat)
    (h : GramVars f x) (pos : x 286 = i) (cnt : i+1+steps = frows f.wide)
    (hb : 1300000*steps+2101300000 ≤ fuel) :
    f.cost 386 x w fuel := by
  have upper := f.maximum
  induction steps generalizing x i fuel with
  | zero =>
    refine factor_gram_start f x w i 2100000100 _ h (by omega) pos ?_ ?_
    · exact Nat.le_trans (by decide : 1200000+2100000100 ≤ 2101300000) hb
    intro y hy yi
    unfold Factor.cost
    fcput (i+1)
    · fcindex
    fcput 0
    · finfer
    fcno
    refine factor_matrix f _ w _ ?_ (by fcbudget)
    fcfixed hy.toFixed
  | succ r ih =>
    refine factor_gram_start f x w i _ _ h (by omega) pos (gram_price r _ hb) ?_
    intro y hy yi
    refine gram_next f y w i r _ hy yi cnt ?_
    intro z hz zp
    exact ih z (i+1) _ hz zp (by omega) le_rfl

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_gram
end ExpLUT

import ExpLUT.FlowFactorGramStore

/-! Each Gram row writes only the lower triangle of this lane. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

theorem factor_gram_row (f : Factor) (x : File) (w i j steps b fuel : Nat)
    (h : GramVars f x) (hi : i < frows f.wide)
    (pi : x 286 = i) (pj : x 287 = j)
    (cnt : j+steps = i)
    (hb : steps*9100+9100+b ≤ fuel)
    (tail : ∀ y, GramVars f y → y 286 = i → f.cost 953 y w b) :
    f.cost 387 x w fuel := by
  have upper := f.maximum
  induction steps generalizing x j fuel with
  | zero =>
    refine factor_gram_value f x w i j (10+b) _ h hi (by omega) pi pj (by omega) ?_
    intro y hy yi yj
    unfold Factor.cost
    fcput (j+1)
    · fcindex
    fcput 0
    · simp [value,put,yi,AluOp.apply,Cmp.on,Cmp.test]; omega
    fcno
    apply Safe.more (b:=b)
    · apply tail
      · fcgram hy
      · simpa [put] using yi
    · fcbudget
  | succ r ih =>
    rw [Nat.add_mul,one_mul] at hb
    refine factor_gram_value f x w i j (r*9100+9110+b) _ h hi (by omega) pi pj (by omega) ?_
    intro y hy yi yj
    unfold Factor.cost
    fcput (j+1)
    · fcindex
    fcput 1
    · simp [value,put,yi,AluOp.apply,Cmp.on,Cmp.test]; omega
    fcyes
    have more : ∀ t : Nat, t+9100+b ≤ t+9110+b-1-1-1 := by
      intro t
      clear hb
      omega
    refine ih _ (j+1) _ ?_ ?_ ?_ (by omega) (more _)
    · fcgram hy
    · simpa [put] using yi
    · simp [put]

theorem factor_gram_start (f : Factor) (x : File) (w i b fuel : Nat)
    (h : GramVars f x) (hi : i < frows f.wide) (pi : x 286 = i)
    (hb : 1200000+b ≤ fuel)
    (tail : ∀ y, GramVars f y → y 286 = i → f.cost 953 y w b) :
    f.cost 386 x w fuel := by
  have upper := f.maximum
  have zero := h.zero
  unfold Factor.cost
  fcput 0
  · fcindex
  refine factor_gram_row f _ w i 0 i b _ ?_ hi ?_ ?_ (by omega) (by fcbudget) tail
  · fcgram h
  · simpa [put] using pi
  · simp [put]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_gram_row
#print axioms Flow.factor_gram_start
end ExpLUT

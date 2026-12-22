import ExpLUT.FlowFactorQuotient

/-! Columnwise division, including all sticky flag exits. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

/-- Divide each entry below the pivot. A detected error skips the
    continuation and publishes this slot's failure status. -/
theorem factor_column (f : Factor) (x : File) (w i j steps b fuel : Nat)
    (h : Fixed f x) (hi : i < frows f.wide) (pi : x 730 = i) (pj : x 729 = j)
    (cnt : j+1+steps = frows f.wide)
    (hb : steps*18400+5+b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 730 = i → f.cost 1382 y w b) :
    f.cost 960 x w fuel := by
  have hi' := f.maximum
  induction steps generalizing x j fuel with
  | zero =>
    unfold Factor.cost
    fcput (j+1)
    · fcindex
    fcput 0
    · finfer
    fcno
    apply Safe.more (b := b)
    · apply tail
      · fcfixed h
      · simpa [put] using pi
    · fcbudget
  | succ k ih =>
    have hk : j+1 < frows f.wide := by omega
    rw [Nat.add_mul,one_mul] at hb
    unfold Factor.cost
    fcput (j+1)
    · fcindex
    fcput 1
    · finfer
    fcyes
    refine factor_quotient f _ w i (j+1) (k*18400+5+b) _ ?_ hi hk ?_ ?_ (by fcbudget) ?_
    · fcfixed h
    · simpa [put] using pi
    · simp [put]
    · intro y hy yi yj
      exact ih y (j+1) _ hy yi yj (by omega) le_rfl

theorem factor_reduce (f : Factor) (x : File) (w i b fuel : Nat)
    (h : Fixed f x) (hi : i < frows f.wide) (pi : x 730 = i)
    (hb : 2400000+b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 730 = i → f.cost 1382 y w b) :
    f.cost 959 x w fuel := by
  have bound := f.maximum
  unfold Factor.cost
  fcput i
  · fcindex
  refine factor_column f _ w i i (frows f.wide-(i+1)) b _ ?_ hi ?_ ?_ (by omega)
    (by fcbudget) tail
  · fcfixed h
  · simpa [put] using pi
  · simp [put]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_column
#print axioms Flow.factor_reduce
end ExpLUT

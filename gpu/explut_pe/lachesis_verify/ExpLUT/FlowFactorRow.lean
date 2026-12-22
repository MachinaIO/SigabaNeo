import ExpLUT.FlowFactorScalePair

/-! Verified footprint and clock for one family of dense factorization steps. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

/-- Repeating the off-diagonal step either exits immediately on a
    sticky error or advances its column, with both paths checked. -/
theorem factor_row (f : Factor) (x : File) (w i j steps b fuel : Nat)
    (h : RowVars f i j x) (hi : i < frows f.wide) (cnt : j+1+steps = frows f.wide)
    (hb : steps*130 + 5 + b ≤ fuel)
    (tail : ∀ y, Fixed f y → y 1451 = i → f.cost 2253 y w b) :
    f.cost 2134 x w fuel := by
  have hi' := f.maximum
  induction steps generalizing x j fuel with
  | zero =>
    unfold Factor.cost
    have hj := h.index
    fcput (j+1)
    · fcindex
    fcput 0
    · finfer
    fcno
    apply Safe.more (b := b)
    · apply tail
      · fcfixed h.toFixed
      · simpa [put] using h.pivot
    · fcbudget
  | succ k ih =>
    have hj := h.index
    have hk : j+1 < frows f.wide := by omega
    rw [Nat.add_mul,one_mul] at hb
    unfold Factor.cost
    fcput (j+1)
    · fcindex
    fcput 1
    · finfer
    fcyes
    refine factor_scale_pair f _ w i (j+1) (k*130+12+b) _ ?_ hi hk ?_ ?_
    · constructor
      · fcfixed h.toFixed
      · simpa [put] using h.pivot
      · simpa [put] using h.row
      · simpa [put] using h.col
      · simp [put]
    · fcbudget
    · intro y hy
      unfold Factor.cost
      fcsplit
      · exact ih y (j+1) _ hy (by omega) (by fcbudget)
      · exact Factor.state_end _ _ hy.toFixed (by fcbudget)

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_row
end ExpLUT

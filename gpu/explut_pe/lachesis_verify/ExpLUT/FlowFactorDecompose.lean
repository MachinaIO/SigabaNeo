import ExpLUT.FlowFactorTrailing
import ExpLUT.FlowFactorPivot
import ExpLUT.FlowFactorFinish

/-! Clock and footprint of the complete factorization after the Gram pass. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

private theorem factor_next (f : Factor) (y : File) (w i r b fuel : Nat)
    (hy : Fixed f y) (yi : y 730 = i) (cnt : i+1+(r+1) = frows f.wide)
    (hb : 13000000+b ≤ fuel)
    (next : ∀ z, Fixed f z → z 725 = i+1 → f.cost 1928 z w b) :
    f.cost 1382 y w fuel := by
  have upper := f.maximum
  unfold Factor.cost
  fcput (i+1)
  · fcindex
  fcput 1
  · finfer
  fcyes
  fcput (i+1)
  · fcindex
  refine factor_trailing f _ w i (i+1) r b _ ?_ (by omega) (by omega)
    ?_ ?_ (by omega) (by fcbudget) next
  · fcfixed hy
  · simpa [put] using yi
  · simp [put]

private theorem factor_price (k fuel : Nat)
    (h : 16000000*(k+1)+16000000 ≤ fuel) :
    2500000+(13000000+(16000000*k+16000000)) ≤ fuel := by
  rw [Nat.mul_succ] at h
  rw [Nat.add_left_comm 13000000, Nat.add_left_comm 2500000]
  rw [Nat.add_assoc] at h
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl (16000000*k))
    (by decide : 2500000+(13000000+16000000) ≤ 16000000+16000000)) h

/-- All pivots, including the final transition to the square root pass.
    No condition on the arithmetic result or success branch is used. -/
theorem factor_decompose (f : Factor) (x : File) (w i steps fuel : Nat)
    (h : Fixed f x) (pos : x 725 = i) (cnt : i+1+steps = frows f.wide)
    (hb : 16000000*steps+16000000 ≤ fuel) :
    f.cost 1928 x w fuel := by
  have upper := f.maximum
  induction steps generalizing x i fuel with
  | zero =>
    refine factor_pivot f x w i 4000000 _ h (by omega) pos (by omega) ?_
    intro y hy yi
    unfold Factor.cost
    fcput (i+1)
    · fcindex
    fcput 0
    · finfer
    fcno
    refine factor_finish f _ w _ ?_ (by fcbudget)
    fcfixed hy
  | succ r ih =>
    refine factor_pivot f x w i _ _ h (by omega) pos (factor_price r _ hb) ?_
    intro y hy yi
    refine factor_next f y w i r (16000000*r+16000000) _ hy yi cnt le_rfl ?_
    intro z hz zp
    exact ih z (i+1) _ hz zp (by omega) le_rfl

theorem factor_matrix (f : Factor) (x : File) (w fuel : Nat)
    (h : Fixed f x) (hb : 2100000000 ≤ fuel) : f.cost 956 x w fuel := by
  have upper := f.maximum
  have lower := f.minimum
  unfold Factor.cost
  fcput 0
  · rfl
  refine factor_decompose f _ w 0 (frows f.wide-1) _ ?_ ?_ (by omega) (by fcbudget)
  · fcfixed h
  · simp [put]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_decompose
#print axioms Flow.factor_matrix
end ExpLUT

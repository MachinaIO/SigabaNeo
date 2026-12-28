import PE.ExpLUT.Bounds.Noise

/-!
# A bound that charges exactly one growth factor per layer

If all fresh errors are at most A, the additive term of one layer is at most
γ · (8τA). Therefore E + 16τA is a nonnegative potential that grows by at
most γ each round. The initial potential has no additional power of D.
This is useful for radix changes with a large digit bound.
-/

namespace AdvancedCryptography.ExpLUT.Bounds
open SigabaNeo.Lattices

variable {R : Type*} [CommRing R] (S : Setting R)

/-- Absorb the inhomogeneous term into one growth factor. -/
theorem delta_relative {β χ C A : ℕ} (hD : 2 ≤ S.gfac) (ht : 1 ≤ S.τ)
    (hβ : β ≤ A) (hχ : χ ≤ A) (hC : C ≤ A) :
    deltaB S β χ C ≤ gammaB S * (8 * S.τ * A) := by
  have hd := deltaInner_le (le_refl S.τ) (le_refl S.gfac) hβ hχ hC ht hD
  unfold deltaB gammaB
  refine (Nat.mul_le_mul_left _ hd).trans ?_
  rw [show S.b + 2 = S.b + 1 + 1 from rfl, pow_succ _ (S.b + 1)]
  exact le_of_eq (by ring)

theorem potential {β χ C A : ℕ} (hD : 2 ≤ S.gfac) (ht : 1 ≤ S.τ)
    (hβ : β ≤ A) (hχ : χ ≤ A) (hC : C ≤ A) (v T : ℕ) :
    (stepBound S β χ C)^[T] v + 16 * S.τ * A ≤ gammaB S ^ T * (v + 16 * S.τ * A) := by
  have hγ : 2 ≤ gammaB S := by
    unfold gammaB
    exact hD.trans ((Nat.le_self_pow (by omega : S.b + 2 ≠ 0) S.gfac).trans
      (Nat.le_mul_of_pos_left _ S.E.W_pos))
  have hd := delta_relative S hD ht hβ hχ hC
  have hs : 2 * (8 * S.τ * A) ≤ gammaB S * (8 * S.τ * A) :=
    Nat.mul_le_mul_right _ hγ
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc (gammaB S) (gammaB S ^ T)]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    have h1 := stepBound_le hD β χ C ((stepBound S β χ C)^[T] v)
    rw [mul_add (gammaB S), show 16 * S.τ * A = 2 * (8 * S.τ * A) by ring, mul_left_comm (gammaB S) 2]
    omega

theorem potential_pow {bw ed et x β χ C v T Tm : ℕ}
    (hD2 : 2 ≤ S.gfac) (ht : 1 ≤ S.τ) (hW : S.E.W ≤ 2 ^ bw) (hD : S.gfac ≤ 2 ^ ed)
    (hτ : S.τ ≤ 2 ^ et) (hβ : β ≤ 2 ^ x) (hχ : χ ≤ 2 ^ x) (hC : C ≤ 2 ^ x) (hv : v ≤ 2 ^ x)
    (hT : T ≤ Tm) :
    (stepBound S β χ C)^[T] v ≤ 2 ^ (Tm * (bw + ed * (S.b + 2)) + (x + et + 5)) := by
  have h := potential S hD2 ht hβ hχ hC v T
  have hγ : gammaB S ^ T ≤ 2 ^ (Tm * (bw + ed * (S.b + 2))) := by
    rw [Nat.mul_comm Tm, pow_mul]
    exact (Nat.pow_le_pow_left (gammaB_le_pow S hW hD) T).trans
      (Nat.pow_le_pow_right Nat.one_le_two_pow hT)
  have h16 : 16 * S.τ * 2 ^ x ≤ 2 ^ (x + et + 4) :=
    pmono (pmul (pmul (pconst (show 16 ≤ 2 ^ 4 by decide)) hτ) (le_refl (2 ^ x))) (by omega)
  exact (Nat.le_add_right _ _).trans (h.trans
    (pmul hγ (padd (pmono hv (by omega : x ≤ x + et + 4)) h16)))

end AdvancedCryptography.ExpLUT.Bounds

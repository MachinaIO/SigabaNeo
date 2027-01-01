import SigabaNeoStd.Lattices.NTT.Split
import SigabaNeoStd.Lattices.RingMatrix

/-!
# The negacyclic adjoint

`conjugate` is the automorphism `X ↦ X⁻¹` of `R[X] / (X^N + 1)`. Its rotation matrix is
the transpose of the original one. In the evaluation domain it permutes the slots. The
slot of a root holds the value at the inverse root. For the odd powers of a primitive
`2N`-th root this is the reversal of the slot index, in the odd-power ordering.
-/

namespace SigabaNeo.Lattices.NTT

open Cslib Matrix SigabaNeo.Lattices.RingMatrix

variable {N q : ℕ} {R : Type*} [CommRing R]

/-- The index of the coefficient read by the adjoint: `0 ↦ 0` and `i ↦ N - i`. -/
def flip (i : Fin N) : Fin N :=
  ⟨if i.val = 0 then 0 else N - i.val, by have := i.isLt; split <;> omega⟩

theorem flip_flip (i : Fin N) : flip (flip i) = i := by
  apply Fin.ext
  have := i.isLt
  simp only [flip]
  split_ifs <;> omega

/-- The adjoint keeps coefficient zero and sends coefficient `i > 0` to `-x[N - i]`. -/
def conjugate (x : Negacyclic R N) : Negacyclic R N :=
  .ofCoeffs fun i ↦ if i.val = 0 then x.coeffs i else -x.coeffs (flip i)

theorem coeffs_conjugate (x : Negacyclic R N) (i : Fin N) :
    (conjugate x).coeffs i = if i.val = 0 then x.coeffs i else -x.coeffs (flip i) := rfl

@[simp] theorem conjugate_zero :
    conjugate (0 : Negacyclic R N) = 0 := by
  ext i
  simp [coeffs_conjugate]

@[simp] theorem conjugate_one :
    conjugate (1 : Negacyclic R N) = 1 := by
  ext i
  by_cases h : i.val = 0
  · simp [coeffs_conjugate, Negacyclic.coeffs_one, h]
  · have hf : (flip i).val ≠ 0 := by simp only [flip, h, ↓reduceIte]; omega
    simp [coeffs_conjugate, Negacyclic.coeffs_one, h, hf]

/-- **The adjoint transposes the rotation matrix.** -/
theorem rotMatrix_conjugate (x : Negacyclic R N) :
    rotMatrix (conjugate x).coeffs = (rotMatrix x.coeffs)ᵀ := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [rotMatrix, Matrix.of_apply, Matrix.transpose_apply, coeffs_conjugate, flip]
  rcases lt_trichotomy j.val i.val with h | h | h
  · have h1 : j.val ≤ i.val := h.le
    have h2 : ¬i.val - j.val = 0 := by omega
    have h3 : ¬i.val ≤ j.val := by omega
    simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    exact congrArg (-x.coeffs ·) (Fin.ext (by dsimp only; omega))
  · have h1 : j.val ≤ i.val := h.le
    have h2 : i.val - j.val = 0 := by omega
    have h3 : i.val ≤ j.val := h.ge
    simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    exact congrArg x.coeffs (Fin.ext (by dsimp only; omega))
  · have h1 : ¬j.val ≤ i.val := by omega
    have h2 : ¬N + i.val - j.val = 0 := by omega
    have h3 : i.val ≤ j.val := h.le
    simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, neg_neg]
    exact congrArg x.coeffs (Fin.ext (by dsimp only; omega))

/-- The coefficient matrix of the conjugate transpose is the transpose. -/
theorem flat_conjugate_transpose {ι κ : Type*} (X : Matrix ι κ (Negacyclic R N)) :
    flat (Xᵀ.map conjugate) = (flat X)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrFun (congrFun (rotMatrix_conjugate (X j i)) a) b

theorem reduce_conjugate (x : Negacyclic ℤ N) :
    reduce N q (conjugate x) = conjugate (reduce N q x) := by
  apply Negacyclic.coeffs_injective
  funext i
  change (((conjugate x).coeffs i : ℤ) : ZMod q) = (conjugate (reduce N q x)).coeffs i
  simp only [coeffs_conjugate]
  split_ifs
  · rfl
  · rw [Int.cast_neg]; rfl

/-- **The adjoint reads the slot of the inverse root.** -/
theorem eval_conjugate [Fact q.Prime] (r : Split N q) (x : Negacyclic (ZMod q) N) {i j : Fin N}
    (h : r.root i * r.root j = 1) : r.eval (conjugate x) i = r.eval x j := by
  simp only [Split.eval]
  refine Fintype.sum_bijective flip (Function.Involutive.bijective flip_flip) _ _ fun k ↦ ?_
  rw [coeffs_conjugate]
  by_cases hk : k.val = 0
  · rw [ite_eq_left hk, show flip k = k from Fin.ext (by simp [flip, hk])]
    simp [hk]
  · have hlt := k.isLt
    have e : r.root j ^ (N - k.val) = -(r.root i ^ k.val) := by
      calc r.root j ^ (N - k.val)
          = r.root j ^ (N - k.val) * (r.root i * r.root j) ^ k.val := by rw [h]; simp
        _ = r.root i ^ k.val * r.root j ^ (N - k.val + k.val) := by rw [mul_pow, pow_add]; ring
        _ = _ := by rw [Nat.sub_add_cancel hlt.le, r.eq]; ring
    rw [ite_eq_right hk, show (flip k).val = N - k.val by simp [flip, hk], e]
    ring

/-- The roots of the slots `i` and `i.rev` of the odd-power order are inverse. -/
theorem root_mul_root_rev [Fact q.Prime] {k : ℕ} (hN : N = 2 ^ k) (hq : q ≠ 2) (ψ : ZMod q)
    (h : ψ ^ N = -1) (i : Fin N) :
    (splitOfRoot hN hq ψ h).root i * (splitOfRoot hN hq ψ h).root i.rev = 1 := by
  have hi := i.isLt
  change ψ ^ (2 * i.val + 1) * ψ ^ (2 * i.rev.val + 1) = 1
  rw [← pow_add, Fin.val_rev,
    show 2 * i.val + 1 + (2 * (N - (i.val + 1)) + 1) = N * 2 by omega, pow_mul, h]
  norm_num

/-- **The reversed stride**: the adjoint reverses the slots of the odd-power order. -/
theorem eval_conjugate_splitOfRoot [Fact q.Prime] {k : ℕ} (hN : N = 2 ^ k) (hq : q ≠ 2)
    (ψ : ZMod q) (h : ψ ^ N = -1) (x : Negacyclic (ZMod q) N) (i : Fin N) :
    (splitOfRoot hN hq ψ h).eval (conjugate x) i =
      (splitOfRoot hN hq ψ h).eval x i.rev :=
  eval_conjugate _ x (root_mul_root_rev hN hq ψ h i)

end SigabaNeo.Lattices.NTT

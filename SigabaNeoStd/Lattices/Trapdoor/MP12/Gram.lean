import SigabaNeoStd.Lattices.NTT.Adjoint
import SigabaNeoStd.Lattices.Trapdoor.MP12.RowSampler

/-!
# Gram matrices of row trapdoors

The integral row bound is the maximum absolute row sum of the coefficient Gram
matrix. Conjugating the ring entries computes the transpose of each rotation block.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open SigabaNeo.Lattices.RingMatrix

open Matrix Cslib NTT
open scoped Matrix
noncomputable section

/-- The largest absolute row sum of the integer Gram matrix. -/
noncomputable def rowBound {m n : ℕ} (X : Integral m n) : ℕ :=
  Finset.univ.sup (fun i ↦ ∑ j, ((Xᵀ * X) i j).natAbs)

theorem rowBound_spec {m n : ℕ} (X : Integral m n) (i : Fin n) :
    ∑ j, |((realM X)ᵀ * realM X) i j| ≤ (rowBound X : ℝ) := by
  have e : (realM X)ᵀ * realM X = (Xᵀ * X).map (Int.castRingHom ℝ) := by
    rw [realM, Matrix.map_mul, Matrix.transpose_map]
  have h : ∑ j, ((Xᵀ * X) i j).natAbs ≤ rowBound X :=
    Finset.le_sup (f := fun i ↦ ∑ j, ((Xᵀ * X) i j).natAbs) (Finset.mem_univ i)
  rw [e]
  calc ∑ j, |(Xᵀ * X).map (Int.castRingHom ℝ) i j|
      = ((∑ j, ((Xᵀ * X) i j).natAbs : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Nat.cast_natAbs]
    _ ≤ _ := by exact_mod_cast h

section General

variable {N m w η : ℕ}

private theorem gram_abs {ρ κ : Type*} [Fintype ρ] [Fintype κ] (Y : Matrix ρ κ ℤ) (i : κ) :
    ∑ j, |(Yᵀ * Y) i j| ≤ ∑ r, |Y r i| * ∑ j, |Y r j| := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun r _ ↦ abs_mul _ _

private theorem one_abs_row {κ : Type*} [Fintype κ] [DecidableEq κ] (r : κ) :
    ∑ j, |(1 : Matrix κ κ ℤ) r j| = 1 := by
  simp [Matrix.one_apply, apply_ite abs]

private theorem one_abs_col {κ : Type*} [Fintype κ] [DecidableEq κ] (j : κ) :
    ∑ r, |(1 : Matrix κ κ ℤ) r j| = 1 := by
  simp [Matrix.one_apply, apply_ite abs]

private theorem upper_entry (t : Trap N m w) (ht : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ))
    (i : Fin m) (k : Fin N) (j : Fin w × Fin N) :
    |flat (rowX t) (.inl i,k) j| ≤ (η : ℤ) :=
  abs_rotMatrix_le (ht j.1 i) k j.2

private theorem lower_entry (t : Trap N m w) (i : Fin w) (k : Fin N) (j : Fin w × Fin N) :
    flat (rowX t) (.inr i,k) j = (1 : Matrix (Fin w × Fin N) (Fin w × Fin N) ℤ) (i,k) j := by
  rw [← flat_identity]
  rfl

/-- Every row of the coefficient matrix has absolute sum at most `η (w N)`. -/
private theorem row_abs_bound (t : Trap N m w) (ht : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ))
    (hη : 1 ≤ η) (r : (Fin m ⊕ Fin w) × Fin N) :
    ∑ j, |flat (rowX t) r j| ≤ (η : ℤ) * (w * N) := by
  obtain ⟨a | a, k⟩ := r
  · refine (Finset.sum_le_sum fun j _ ↦ upper_entry t ht a k j).trans_eq ?_
    simp
    ring
  · simp_rw [lower_entry, one_abs_row]
    have h : 1 ≤ η * (w * N) := Nat.mul_pos hη (Nat.mul_pos a.pos k.pos)
    exact_mod_cast h

private theorem gram_flat_bound (t : Trap N m w) (ht : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ))
    (i : Fin w × Fin N) :
    ∑ r, |flat (rowX t) r i| * ∑ j, |flat (rowX t) r j| ≤
      1 + (m : ℤ) * N * (η : ℤ)^2 * (w * N) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, add_comm]
  apply add_le_add
  · simp_rw [lower_entry, one_abs_row, mul_one]
    exact ((Fintype.sum_prod_type
      (fun r ↦ |(1 : Matrix (Fin w × Fin N) (Fin w × Fin N) ℤ) r i|)).symm.trans
        (one_abs_col i)).le
  · refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul (upper_entry t ht a k i)
        (Finset.sum_le_sum fun j _ ↦ upper_entry t ht a k j)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).trans_eq ?_
    simp
    ring

/-- The Gram row bound for a trapdoor with entries of size at most `η`. -/
theorem rowBound_general (t : Trap N m w) (ht : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ)) :
    rowBound (flatFin (rowX t)) ≤ 1 + m * N * η^2 * (w * N) := by
  refine Finset.sup_le fun i _ ↦ ?_
  have e : (flatFin (rowX t))ᵀ * flatFin (rowX t) =
      ((flat (rowX t))ᵀ * flat (rowX t)).submatrix
        (Fintype.equivFin _).symm (Fintype.equivFin _).symm := by
    rw [flatFin, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  have h := (gram_abs (flat (rowX t)) ((Fintype.equivFin _).symm i)).trans (gram_flat_bound t ht _)
  rw [e]
  zify
  simp only [Matrix.submatrix_apply]
  rw [Equiv.sum_comp (Fintype.equivFin (Fin w × Fin N)).symm
    (fun j ↦ |((flat (rowX t))ᵀ * flat (rowX t)) ((Fintype.equivFin _).symm i) j|)]
  exact h

/-- The correction bound for any row trapdoor and bounded gadget sample. -/
theorem row_correction_bound (t : Trap N m w) (ht : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ))
    (hη : 1 ≤ η) {B : ℝ} (hB : 0 ≤ B) {z : ZV (flatRows (Fin w) N)}
    (hz : ∀ j, |(z j : ℝ)| ≤ B) (i : Fin (flatRows (Fin m ⊕ Fin w) N)) :
    |((flatFin (rowX t) *ᵥ z) i : ℝ)| ≤ η * w * N * B := by
  have hr : ∑ j, |flatFin (rowX t) i j| ≤ (η : ℤ) * (w * N) := by
    simp only [flatFin, Matrix.submatrix_apply]
    rw [Equiv.sum_comp (Fintype.equivFin (Fin w × Fin N)).symm
      (fun j ↦ |flat (rowX t) ((Fintype.equivFin _).symm i) j|)]
    exact row_abs_bound t ht hη _
  have hr' : ∑ j, |((flatFin (rowX t) i j : ℤ) : ℝ)| ≤ η * (w * N) := by exact_mod_cast hr
  calc |((flatFin (rowX t) *ᵥ z) i : ℝ)|
      = |∑ j, ((flatFin (rowX t) i j : ℤ) : ℝ) * z j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, |((flatFin (rowX t) i j : ℤ) : ℝ)| * B :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _))
    _ ≤ η * (w * N) * B := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hr' hB
    _ = η * w * N * B := by ring

end General

variable {N w m p : ℕ}

def adjoint (t : Trap N m w) := (rowX t)ᵀ.map conjugate

theorem adjoint_flat (t : Trap N m w) : flatFin (adjoint t) = (flatFin (rowX t))ᵀ := by
  rw [adjoint, flatFin, flatFin, flat_conjugate_transpose, transpose_submatrix]

theorem adjoint_mul (t : Trap N m w) (v : (Fin m ⊕ Fin w) → Negacyclic (ZMod p) N) (j : Fin w) :
    ((adjoint t).map (reduce N p) *ᵥ v) j =
    (∑ i, conjugate (reduce N p (t j i)) * v (.inl i)) + v (.inr j) := by
  simp only [adjoint, mulVec, dotProduct, Fintype.sum_sum_type, map_apply, transpose_apply,
    rowX, fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply, reduce_conjugate, Matrix.one_apply]
  simp [apply_ite (reduce N p), apply_ite conjugate, ite_mul]

def gram (t : Trap N m w) := adjoint t * rowX t

theorem gram_entry (t : Trap N m w) (j k : Fin w) :
    gram t j k = (∑ i, conjugate (t j i) * t k i) + if j = k then 1 else 0 := by
  simp only [gram, adjoint, Matrix.mul_apply, Fintype.sum_sum_type, map_apply, transpose_apply,
    rowX, fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply, Matrix.one_apply]
  simp [apply_ite conjugate, eq_comm]

theorem gram_flat (t : Trap N m w) :
    flatFin (gram t) = (flatFin (rowX t))ᵀ * flatFin (rowX t) := by
  rw [← adjoint_flat]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, flatFin_mul, flatFin_mul, flatFin_mul, asPolys_coeffOrder,
    Matrix.mulVec_mulVec]
  rfl

theorem coeff_bound (t : Trap N m w) {η : ℕ} (h : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ))
    (j k : Fin w) (r : Fin N) :
    |(gram t j k).coeffs r| ≤ (m : ℤ)*N*η^2+1 := by
  rw [gram_entry, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_sum,
    Finset.sum_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hg (i) : |(conjugate (t j i) * t k i).coeffs r| ≤ (N : ℤ)*η^2 := by
      rw [Negacyclic.coeffs_mul, ← rotMatrix_mulVec, rotMatrix_conjugate, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin N, (η : ℤ)*η := Finset.sum_le_sum fun s _ ↦ by
          rw [abs_mul, transpose_apply]
          exact mul_le_mul (abs_rotMatrix_le (h j i) s r) (h k i s)
            (abs_nonneg _) (by positivity)
        _ = _ := by simp [pow_two]
    exact (Finset.sum_le_sum fun i _ ↦ hg i).trans_eq (by simp [mul_assoc])
  · split
    · rw [Negacyclic.coeffs_one]
      split <;> norm_num
    · simp

/-- Every rotation reads the same set of absolute values. -/
theorem row_abs [NeZero N] (x : Negacyclic ℤ N) (i : Fin N) :
    ∑ j, (rotMatrix x.coeffs i j).natAbs = ∑ j, (x.coeffs j).natAbs := by
  refine Eq.trans ?_ ((Equiv.subLeft i).sum_comp fun j ↦ (x.coeffs j).natAbs)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = (x.coeffs (i-j)).natAbs
  simp only [rotMatrix, Matrix.of_apply]
  split
  · congr 2
    apply Fin.ext
    rw [Fin.val_sub, show N - j.val + i.val = N + (i.val - j.val) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Int.natAbs_neg]
    congr 2
    apply Fin.ext
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    dsimp only
    omega

/-- The maximum of the absolute sums over polynomial blocks. -/
def gramNorm (t : Trap N m w) :=
  Finset.univ.sup fun j ↦ ∑ k, ∑ r, ((gram t j k).coeffs r).natAbs

theorem norm_eq [NeZero N] (t : Trap N m w) :
    gramNorm t = rowBound (flatFin (rowX t)) := by
  let e := Fintype.equivFin (Fin w × Fin N)
  let f := fun j ↦ ∑ k, ∑ r, ((gram t j k).coeffs r).natAbs
  have h (i) : ∑ r, (flatFin (gram t) i r).natAbs = f (e.symm i).1 := by
    unfold flatFin
    simp only [submatrix_apply]
    rw [Equiv.sum_comp e.symm (fun j ↦ (flat (gram t) (e.symm i) j).natAbs),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ row_abs (gram t (e.symm i).1 j) (e.symm i).2
  rw [rowBound, ← gram_flat]
  simp_rw [h]
  apply le_antisymm
  · refine Finset.sup_le fun j _ ↦ ?_
    have := Finset.le_sup (f := fun i ↦ f (e.symm i).1)
      (Finset.mem_univ (e (j,0)))
    rw [Equiv.symm_apply_apply] at this
    exact this
  · exact Finset.sup_le fun i _ ↦ Finset.le_sup (f := f) (Finset.mem_univ _)

end
end SigabaNeo.Lattices.Trapdoor.MP12

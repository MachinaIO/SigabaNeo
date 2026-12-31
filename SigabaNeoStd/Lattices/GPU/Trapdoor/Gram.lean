import SigabaNeoStd.Lattices.Trapdoor.MP12.RowProfile

/-!
# The Gram row bound of a generated trapdoor

`rowBound X` is the largest absolute row sum of the integer Gram matrix `Xᵀ X`. For the
coefficient matrix `(T; I)` of a generated key the upper block has entries of size at most
`η` and the lower block is the identity, so every row sum is at most
`1 + m N η² (w N)`. With the constants of the CUDA profile this is below `2^35`.

`correction_bound` bounds the coordinates of `X z` for a gadget sample `z` whose
coordinates are bounded by `64 G`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open SigabaNeo.Lattices.Trapdoor.MP12 Matrix Cslib
open scoped Matrix SigabaNeo.Lattices.Trapdoor.MP12.Profile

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
private theorem row_abs (t : Trap N m w) (ht : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ))
    (hη : 1 ≤ η) (r : (Fin m ⊕ Fin w) × Fin N) :
    ∑ j, |flat (rowX t) r j| ≤ (η : ℤ) * (w * N) := by
  obtain ⟨a | a, k⟩ := r
  · refine (Finset.sum_le_sum fun j _ ↦ upper_entry t ht a k j).trans_eq ?_
    simp
    ring
  · simp_rw [lower_entry, one_abs_row]
    have h : 1 ≤ η * (w * N) := Nat.mul_pos hη (Nat.mul_pos a.pos k.pos)
    exact_mod_cast h

private theorem gram_flat (t : Trap N m w) (ht : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ))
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
  have h := (gram_abs (flat (rowX t)) ((Fintype.equivFin _).symm i)).trans (gram_flat t ht _)
  rw [e]
  zify
  simp only [Matrix.submatrix_apply]
  rw [Equiv.sum_comp (Fintype.equivFin (Fin w × Fin N)).symm
    (fun j ↦ |((flat (rowX t))ᵀ * flat (rowX t)) ((Fintype.equivFin _).symm i) j|)]
  exact h

end General

variable {b w : ℕ} {a : Profile.Public w} {t : Profile.Secret w}

theorem coordinates_le (h : Profile.Generated b a t) : flatRows (Fin w) 1024 ≤ 2^16 := by
  have := h.digits
  simp only [flatRows, Fintype.card_prod, Fintype.card_fin]
  omega

/-- The Gram row bound of a generated key in the CUDA profile. -/
theorem rowBound_le (h : Profile.Generated b a t) : rowBound (flatFin (rowX t)) ≤ 2^35 := by
  have ht := (generated_row (η := 2) (b := b) h.generated.choose_spec).2
  refine (rowBound_general t ht).trans ?_
  have := h.digits
  omega

/-- The trapdoor moves a bounded gadget sample by a bounded amount in every coordinate. -/
theorem correction_bound (h : Profile.Generated b a t) {z : ZV (flatRows (Fin w) 1024)}
    (hz : ∀ j, |(z j : ℝ)| ≤ 64 * Profile.G b)
    (i : Fin (flatRows (Fin 136 ⊕ Fin w) 1024)) :
    |((flatFin (rowX t) *ᵥ z) i : ℝ)| ≤ 2 * w * 1024 * 64 * Profile.G b := by
  have ht := (generated_row (η := 2) (b := b) h.generated.choose_spec).2
  have hG : 0 ≤ Profile.G b := by
    unfold Profile.G
    positivity
  have hr : ∑ j, |flatFin (rowX t) i j| ≤ (2 : ℤ) * (w * 1024) := by
    simp only [flatFin, Matrix.submatrix_apply]
    rw [Equiv.sum_comp (Fintype.equivFin (Fin w × Fin 1024)).symm
      (fun j ↦ |flat (rowX t) ((Fintype.equivFin _).symm i) j|)]
    exact_mod_cast row_abs t ht (by norm_num) _
  have hr' : ∑ j, |((flatFin (rowX t) i j : ℤ) : ℝ)| ≤ 2 * (w * 1024) := by exact_mod_cast hr
  calc |((flatFin (rowX t) *ᵥ z) i : ℝ)|
      = |∑ j, ((flatFin (rowX t) i j : ℤ) : ℝ) * z j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, |((flatFin (rowX t) i j : ℤ) : ℝ)| * (64 * Profile.G b) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _))
    _ ≤ 2 * (w * 1024) * (64 * Profile.G b) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hr' (by positivity)
    _ = 2 * w * 1024 * 64 * Profile.G b := by ring

end SigabaNeo.Lattices.GPU.Trapdoor

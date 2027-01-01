import Mathlib.Data.Real.Basic
import SigabaNeoStd.Lattices.Homomorphic.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Short integer lifts of ring matrices and their coefficient matrices

The centered lift preserves the syndrome and the coefficient bound. A block of the resulting matrix
is the negacyclic rotation matrix of one ring element.
-/

namespace SigabaNeo.Lattices

open Cslib

variable {Q N : ℕ} {P : Type*}

/-- A family of ring elements, indexed by polynomial and coefficient. -/
def famCoeffs : (P → Negacyclic (ZMod Q) N) ≃ (P × Fin N → ZMod Q) :=
  (Equiv.arrowCongr (Equiv.refl P) Negacyclic.coeffsEquiv).trans (Equiv.curry _ _ _).symm

@[simp] theorem famCoeffs_apply (v : P → Negacyclic (ZMod Q) N) (p : P) (j : Fin N) :
    famCoeffs v (p, j) = (v p).coeffs j := rfl

end SigabaNeo.Lattices

namespace SigabaNeo.Lattices.RingMatrix

open Cslib Matrix

variable {N q : ℕ} {ρ ι κ : Type*}

/-- The modular reduction on the coefficient ring, including negacyclic products. -/
def reduce (N q : ℕ) : Negacyclic ℤ N →+* Negacyclic (ZMod q) N where
  toFun f := .ofCoeffs fun i ↦ (f.coeffs i : ZMod q)
  map_zero' := by ext i; simp
  map_one' := by ext i; by_cases h : i.val = 0 <;> simp [h]
  map_add' _ _ := by ext i; simp
  map_mul' a b := by
    apply Negacyclic.coeffs_injective
    exact map_negacyclicMul (Int.castRingHom (ZMod q)) a.coeffs b.coeffs

/-! ### The centered lift -/

/-- The lift with coefficients in `(−q/2, q/2]`. -/
def centerLift (a : Negacyclic (ZMod q) N) : Negacyclic ℤ N :=
  .ofCoeffs fun i => (a.coeffs i).valMinAbs

@[simp] theorem coeffs_centerLift (a : Negacyclic (ZMod q) N) (i : Fin N) :
    (centerLift a).coeffs i = (a.coeffs i).valMinAbs := rfl

theorem reduce_centerLift [NeZero q] (a : Negacyclic (ZMod q) N) :
    reduce N q (centerLift a) = a := by
  apply Negacyclic.coeffs_injective
  funext i
  change (((centerLift a).coeffs i : ℤ) : ZMod q) = a.coeffs i
  rw [coeffs_centerLift, ZMod.coe_valMinAbs]

/-- **The lift is short**: its coefficients are bounded by the centered norm. -/
theorem abs_coeffs_centerLift (a : Negacyclic (ZMod q) N) (i : Fin N) :
    |(centerLift a).coeffs i| ≤ (cnorm a : ℤ) := by
  rw [coeffs_centerLift, ← Int.natCast_natAbs]
  exact_mod_cast zabs_coeffs_le_cnorm a i

/-- The entrywise centered lift of a matrix. -/
def liftMat (X : Matrix ι κ (Negacyclic (ZMod q) N)) : Matrix ι κ (Negacyclic ℤ N) :=
  X.map centerLift

theorem liftMat_reduce [NeZero q] (X : Matrix ι κ (Negacyclic (ZMod q) N)) :
    (liftMat X).map (reduce N q) = X := by
  ext i j : 1
  exact reduce_centerLift _

/-- **The lift preserves syndromes**: for a public matrix `A` and integer vectors `p`, `z`, the
reduction of `p + X̃ z` has the syndrome `A p + (A X) z`. -/
theorem mulVec_reduce_lift [NeZero q] [Fintype ι] [Fintype κ]
    (A : Matrix ρ ι (Negacyclic (ZMod q) N)) (X : Matrix ι κ (Negacyclic (ZMod q) N))
    (p : ι → Negacyclic ℤ N) (z : κ → Negacyclic ℤ N) :
    A *ᵥ (fun i => reduce N q ((p + liftMat X *ᵥ z) i)) =
      A *ᵥ (fun i => reduce N q (p i)) + (A * X) *ᵥ (fun j => reduce N q (z j)) := by
  have h : (fun i => reduce N q ((p + liftMat X *ᵥ z) i)) =
      (fun i => reduce N q (p i)) + X *ᵥ (fun j => reduce N q (z j)) := by
    funext i
    rw [Pi.add_apply, Pi.add_apply, map_add, RingHom.map_mulVec, liftMat_reduce]
    rfl
  rw [h, Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-! ### The coefficient matrix -/

/-- Block matrix for negacyclic multiplication on coefficients. -/
def flat {R : Type*} [CommRing R] (X : Matrix ι κ (Negacyclic R N)) : Matrix (ι × Fin N) (κ × Fin N) R :=
  Matrix.of fun ia jb => rotMatrix (X ia.1 jb.1).coeffs ia.2 jb.2

/-- The coefficients of a vector. -/
def flatVec {R α : Type*} [CommRing R] (z : α → Negacyclic R N) : α × Fin N → R :=
  fun jb => (z jb.1).coeffs jb.2

theorem flat_mulVec {R : Type*} [CommRing R] [Fintype κ] (X : Matrix ι κ (Negacyclic R N)) (z : κ → Negacyclic R N) :
    flat X *ᵥ flatVec z = flatVec (X *ᵥ z) := by
  funext ⟨i, a⟩
  simp only [Matrix.mulVec, dotProduct, flat, flatVec, Matrix.of_apply, Fintype.sum_prod_type,
    Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← rotMatrix_mulVec]
  rfl

theorem flatVec_add {α : Type*} (x y : α → Negacyclic ℤ N) :
    flatVec (x + y) = flatVec x + flatVec y := rfl

/-- **The entries of the coefficient matrix of the lift** are bounded by the centered norms of the
entries. -/
theorem abs_flat_liftMat_le (X : Matrix ι κ (Negacyclic (ZMod q) N)) {B : ℕ}
    (hX : ∀ i j, cnorm (X i j) ≤ B) (r : ι × Fin N) (c : κ × Fin N) :
    |flat (liftMat X) r c| ≤ (B : ℤ) :=
  abs_rotMatrix_le (fun i => (abs_coeffs_centerLift _ i).trans (by exact_mod_cast hX _ _)) _ _

/-! ### The quadratic bound -/

/-- **Entry bounds give the quadratic bound**: `‖X v‖² ≤ (#rows · #columns · B²) ‖v‖²`. -/
theorem sum_sq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) {B : ℝ}
    (hX : ∀ i j, |X i j| ≤ B) (v : n → ℝ) :
    ∑ i, ((X *ᵥ v) i) ^ 2 ≤
      (Fintype.card m * Fintype.card n * B ^ 2) * ∑ j, (v j) ^ 2 := by
  have hv : 0 ≤ ∑ j, (v j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow : ∀ i, ((X *ᵥ v) i) ^ 2 ≤ (Fintype.card n * B ^ 2) * ∑ j, (v j) ^ 2 := by
    intro i
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => X i j) v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hv
    calc ∑ j, (X i j) ^ 2 ≤ ∑ _j : n, B ^ 2 :=
          Finset.sum_le_sum fun j _ => sq_le_sq' (neg_le_of_abs_le (hX i j)) (le_of_abs_le (hX i j))
      _ = Fintype.card n * B ^ 2 := by simp
  calc ∑ i, ((X *ᵥ v) i) ^ 2 ≤ ∑ _i : m, (Fintype.card n * B ^ 2) * ∑ j, (v j) ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by simp; ring

end SigabaNeo.Lattices.RingMatrix

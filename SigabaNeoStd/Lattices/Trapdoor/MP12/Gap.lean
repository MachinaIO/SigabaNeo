import SigabaNeoStd.Lattices.Trapdoor.MP12.Basic
import SigabaNeoStd.Lattices.Trapdoor.MP12.SamplePre

/-!
# The gap condition of the generic sampler from entry bounds

For a matrix `X` over `ℤ_q[X]/(X^N + 1)` with entries of centered norm at most `B`, `realMat X` is
the real coefficient matrix of its short integer lift, indexed by `Fin`. It satisfies the
condition `Gap` of `SigabaNeoStd.Lattices.Trapdoor.MP12.Precision`,
`2 g² ‖X v‖² ≤ s² ‖v‖²`, as soon as

`2 g² · #rows · #columns · B² ≤ s²`  (`gap_realMat`),

a condition on the **entry bound and the shape only**. Two trapdoor matrices with the same shape
and the same entry bound therefore admit the same public width `s`.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open SigabaNeo.Lattices.RingMatrix

open Cslib Matrix

variable {N q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The rows of the coefficient matrix. -/
abbrev flatRows (ι : Type*) [Fintype ι] (N : ℕ) : ℕ := Fintype.card (ι × Fin N)

noncomputable def flatFin {R : Type*} [CommRing R] (X : Matrix ι κ (Negacyclic R N)) :
    Matrix (Fin (flatRows ι N)) (Fin (flatRows κ N)) R :=
  (flat X).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm

/-- The coefficient matrix of the centered lift, with the ordering of `rowRotFin`. -/
noncomputable abbrev realMat (X : Matrix ι κ (Negacyclic (ZMod q) N)) :=
  realM (flatFin (liftMat X))

theorem abs_realMat_le (X : Matrix ι κ (Negacyclic (ZMod q) N)) {B : ℕ}
    (hX : ∀ i j, cnorm (X i j) ≤ B) (r : Fin (flatRows ι N)) (c : Fin (flatRows κ N)) :
    |realMat X r c| ≤ (B : ℝ) := by
  simp only [realMat, realM, flatFin, Int.coe_castRingHom, Matrix.submatrix_apply, Matrix.map_apply]
  exact_mod_cast abs_flat_liftMat_le X hX _ _

/-- The real matrix acts as the integer coefficient matrix. -/
theorem realMat_mulVec (X : Matrix ι κ (Negacyclic (ZMod q) N)) (v : κ × Fin N → ℤ) :
    realMat X *ᵥ (fun t => (v ((Fintype.equivFin _).symm t) : ℝ)) =
      fun t => ((flat (liftMat X) *ᵥ v) ((Fintype.equivFin _).symm t) : ℝ) := by
  funext t
  simp only [realMat, realM, flatFin, Int.coe_castRingHom, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.map_apply,
    Int.cast_sum, Int.cast_mul]
  exact (Fintype.equivFin (κ × Fin N)).symm.sum_comp
    (fun c => ((flat (liftMat X) ((Fintype.equivFin _).symm t) c : ℤ) : ℝ) * (v c : ℝ))

/-- **The gap condition from the entry bound.** -/
theorem gap_realMat (X : Matrix ι κ (Negacyclic (ZMod q) N)) {B : ℕ}
    (hX : ∀ i j, cnorm (X i j) ≤ B) {s g : ℝ} (hs : 16 ≤ s) (hg : 16 ≤ g)
    (h : 2 * g ^ 2 * (flatRows ι N * flatRows κ N * (B : ℝ) ^ 2) ≤ s ^ 2) :
    Gap (realMat X) s g where
  width := hs
  gadget := hg
  bound v := by
    have hb := sum_sq_mulVec_le (realMat X) (abs_realMat_le X hX) v
    simp only [Fintype.card_fin] at hb
    have hv : 0 ≤ sq v := sq_nonneg' v
    calc 2 * g ^ 2 * sq (realMat X *ᵥ v)
        ≤ 2 * g ^ 2 * ((flatRows ι N * flatRows κ N * (B : ℝ) ^ 2) * sq v) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (2 * g ^ 2 * (flatRows ι N * flatRows κ N * (B : ℝ) ^ 2)) * sq v := by ring
      _ ≤ s ^ 2 * sq v := mul_le_mul_of_nonneg_right h hv

end SigabaNeo.Lattices.Trapdoor.MP12

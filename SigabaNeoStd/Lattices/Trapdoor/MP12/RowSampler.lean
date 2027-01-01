import SigabaNeoStd.Lattices.Trapdoor.MP12.FiniteGen
import SigabaNeoStd.Lattices.Trapdoor.MP12.Ring
import SigabaNeoStd.Lattices.Trapdoor.MP12.Acceptance

/-!
# From a generated key to a Gaussian preimage

One gadget row serves all ring coefficients. We charge the actual identity
block in the squared norm of the trapdoor. Treating that block as dense
would unnecessarily exclude longer gadget expansions.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open SigabaNeo.Lattices.RingMatrix

open scoped ENNReal
noncomputable section

open Cslib Cslib.Probability Matrix
open scoped Matrix

variable {N m w q b η ta tt : ℕ} {s g : ℝ}

/-- The public powers of the base as constant polynomials. -/
def rowGadget (N q b : ℕ) (j : Fin w) : Negacyclic (ZMod q) N :=
  b ^ j.val • (1 : Negacyclic (ZMod q) N)

/-- The integer matrix applied to the gadget sample. -/
def rowX (t : Trap N m w) : Matrix (Fin m ⊕ Fin w) (Fin w) (Negacyclic ℤ N) :=
  Matrix.fromRows (Matrix.of fun i j ↦ t j i) 1

def oneRow (a : Row N m w q) : Matrix Unit (Fin m ⊕ Fin w) (Negacyclic (ZMod q) N) :=
  Matrix.of fun _ ↦ a

theorem rowX_mul (t : Trap N m w) (z : Fin w → Negacyclic ℤ N) :
    rowX t *ᵥ z = extend t z := by
  rw [rowX, fromRows_mulVec, one_mulVec]
  rfl

theorem rowX_mod (t : Trap N m w) (v : Fin w → Negacyclic (ZMod q) N) :
    (rowX t).map (reduce N q) *ᵥ v = extend (residues q t) v := by
  have e : (rowX t).map (reduce N q) =
      Matrix.fromRows (Matrix.of fun i j ↦ residues q t j i) 1 := by
    ext i j
    cases i <;> simp [rowX, residues, Matrix.one_apply, apply_ite (reduce N q)]
  rw [e, fromRows_mulVec, one_mulVec]
  rfl

theorem represents_row (a : Left N m q) (t : Trap N m w) (b : ℕ) :
    Represents (flatFin (oneRow (publicRow a (rowGadget N q b) (residues q t))))
      (flatFin (rowX t)) (gadget q b (digitOrder N (Equiv.punitProd (Fin w)))) := by
  apply ringRepresents
  intro v i j
  rw [rowX_mod]
  change (∑ l, publicRow a (rowGadget N q b) (residues q t) l * extend (residues q t) v l).coeffs j =
    ∑ c, (b : ZMod q)^c.val * (v c).coeffs j
  rw [publicRow_extend, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [rowGadget, smul_mul_assoc, one_mul, Negacyclic.coeffs_smul, Pi.smul_apply,
    nsmul_eq_mul, Nat.cast_pow]

/-- The two invariants hold for every successful finite key tape. -/
theorem generated_row [Fact q.Prime] {r : KeyTape N m w ta tt} {a : Row N m w q}
    {t : Trap N m w} (hk : trapGenWords η (rowGadget N q b) r = some (a,t)) :
    Represents (flatFin (oneRow a)) (flatFin (rowX t))
        (gadget q b (digitOrder N (Equiv.punitProd (Fin w)))) ∧
      ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ) := by
  unfold trapGenWords at hk
  cases ha : draw (leftEquiv N m q) r.1 with
  | none => simp [ha] at hk
  | some a' =>
    cases hx : draw (codeEquiv N m w (2 * η + 1)) r.2 with
    | none => simp [ha, hx] at hk
    | some x =>
      simp [ha, hx, trapGen] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨represents_row _ _ _, fun j i l ↦ short_bound _ (x j i l)⟩

theorem flat_identity :
    flat (1 : Matrix (Fin w) (Fin w) (Negacyclic ℤ N)) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let z : Fin w → Negacyclic ℤ N := fun a ↦ .ofCoeffs fun j ↦ (Pi.single i 1 : Fin w × Fin N → ℤ) (a,j)
  have hc : flatVec z = Pi.single i 1 := rfl
  rw [← hc, flat_mulVec, one_mulVec, one_mulVec]

/-- Sum of squared entries of the rectangular coefficient matrix. -/
theorem row_frobenius (t : Trap N m w) (ht : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ)) :
    ∑ i, ∑ j, (realM (flatFin (rowX t)) i j)^2 ≤
      (m : ℝ) * N * (w * (N : ℝ)) * (η : ℝ)^2 + w * (N : ℝ) := by
  let f (i : (Fin m ⊕ Fin w) × Fin N) (j : Fin w × Fin N) :=
    ((flat (rowX t) i j : ℤ) : ℝ)^2
  have fin : ∑ i, ∑ j, (realM (flatFin (rowX t)) i j)^2 = ∑ i, ∑ j, f i j := by
    let ei := (Fintype.equivFin ((Fin m ⊕ Fin w) × Fin N)).symm
    let ej := (Fintype.equivFin (Fin w × Fin N)).symm
    change ∑ i, ∑ j, f (ei i) (ej j) = _
    simp_rw [fun i ↦ ej.sum_comp (f (ei i))]
    exact ei.sum_comp (fun i ↦ ∑ j, f i j)
  have lhs (i : Fin m) (k : Fin N) (j : Fin w × Fin N) :
      f (.inl i,k) j ≤ (η : ℝ)^2 := by
    have h : |((flat (rowX t) (.inl i,k) j : ℤ) : ℝ)| ≤ η := by
      exact_mod_cast (show |flat (rowX t) (.inl i,k) j| ≤ (η:ℤ) from
        abs_rotMatrix_le (ht j.1 i) k j.2)
    exact sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  have rhs (i : Fin w) (k : Fin N) : ∑ j, f (.inr i,k) j = 1 := by
    change ∑ j, ((flat (1 : Matrix (Fin w) (Fin w) (Negacyclic ℤ N)) (i,k) j : ℤ) : ℝ)^2 = 1
    rw [flat_identity]
    simp [Matrix.one_apply]
  rw [fin, Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply add_le_add
  · refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
      Finset.sum_le_sum fun j _ ↦ lhs i k j).trans_eq ?_
    simp
    ring
  · simp_rw [rhs]
    simp

/-- One norm budget controls both the spectral gap and the mass of a proposal. -/
theorem gap_and_mass {d k : ℕ} {X : Matrix (Fin d) (Fin k) ℝ}
    (hs : 16 ≤ s) (hg : 16 ≤ g) (h : 2 * g^2 * (∑ i, ∑ j, (X i j)^2) ≤ s^2) :
    Gap X s g ∧ ∑ i, rowGap X s g i ≤ 1/2 := by
  constructor
  · refine ⟨hs, hg, fun v ↦ ?_⟩
    have ht : sq (X *ᵥ v) ≤ (∑ i, ∑ j, (X i j)^2) * sq v := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (X i) v
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * g^2)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (sq_nonneg' _))
  · simp only [rowGap, mulVec_single_one, sq, Matrix.col_apply, transpose_apply, ← Finset.mul_sum]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by linarith : 0 < s) 2)]
    linarith

theorem row_gap_and_mass (t : Trap N m w) (ht : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ))
    (hs : 16 ≤ s) (hg : 16 ≤ g)
    (h : 2 * g^2 * ((m : ℝ) * N * (w * (N : ℝ)) * (η : ℝ)^2 + w * (N : ℝ)) ≤ s^2) :
    Gap (realM (flatFin (rowX t))) s g ∧
      ∑ i, rowGap (realM (flatFin (rowX t))) s g i ≤ 1/2 :=
  gap_and_mass hs hg ((mul_le_mul_of_nonneg_left (row_frobenius t ht) (by positivity)).trans h)

end
end SigabaNeo.Lattices.Trapdoor.MP12

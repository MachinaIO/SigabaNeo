import SigabaNeoStd.Lattices.Homomorphic.RingGauss
import SigabaNeoStd.Lattices.Homomorphic.GTrapdoor

/-!
# Rectangular gadget trapdoors

The short columns are stored as integers. Only the public row and syndrome are reduced.
The left width and the number of gadget digits are independent. In particular the
regularity argument must be allowed to use more columns than there are digits.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open Cslib
open scoped Matrix

variable {R : Type*} [CommRing R] {m w N q : ℕ}

/-- Columns of the trapdoor, in column-major order. -/
abbrev Columns (R : Type*) (m w : ℕ) := Fin w → Fin m → R

def publicRow (a : Fin m → R) (g : Fin w → R) (t : Columns R m w) :
    Fin m ⊕ Fin w → R :=
  Sum.elim a fun j ↦ g j - ∑ i, a i * t j i

def extend (t : Columns R m w) (z : Fin w → R) : Fin m ⊕ Fin w → R :=
  Sum.elim (fun i ↦ ∑ j, t j i * z j) z

theorem publicRow_extend (a : Fin m → R) (g : Fin w → R) (t : Columns R m w)
    (z : Fin w → R) :
    ∑ i, publicRow a g t i * extend t z i = ∑ j, g j * z j := by
  simp only [publicRow, extend, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.mul_sum, sub_mul, Finset.sum_mul, mul_assoc, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, add_sub_cancel]

/-- The two existing square blocks are the square instance of the rectangular row. -/
theorem publicRow_square (a : Fin w → R) (d : GadgetDigits R w)
    (t : Matrix (Fin w) (Fin w) R) (j : Fin w) :
    publicRow a d.g (fun k i ↦ t i k) (.inl j) = gTrapdoorMatrix d a t 0 (0, j) ∧
    publicRow a d.g (fun k i ↦ t i k) (.inr j) = gTrapdoorMatrix d a t 0 (1, j) := by
  simp [publicRow, gTrapdoorMatrix]

/-- The modular reduction on the coefficient ring, including negacyclic products. -/
def reduce (N q : ℕ) : Negacyclic ℤ N →+* Negacyclic (ZMod q) N where
  toFun f := .ofCoeffs fun i ↦ (f.coeffs i : ZMod q)
  map_zero' := by ext i; simp
  map_one' := by ext i; by_cases h : i.val = 0 <;> simp [h]
  map_add' _ _ := by ext i; simp
  map_mul' a b := by
    apply Negacyclic.coeffs_injective
    exact map_negacyclicMul (Int.castRingHom (ZMod q)) a.coeffs b.coeffs

/-- Reduce each polynomial of a short column only at the boundary to public operations. -/
def residues (q : ℕ) (t : Columns (Negacyclic ℤ N) m w) :
    Columns (Negacyclic (ZMod q) N) m w :=
  fun j i ↦ reduce N q (t j i)

def syndrome {ι : Type*} [Fintype ι] (a : ι → Negacyclic (ZMod q) N)
    (x : ι → Negacyclic ℤ N) : Negacyclic (ZMod q) N :=
  ∑ i, a i * reduce N q (x i)

theorem syndrome_add {ι : Type*} [Fintype ι] (a : ι → Negacyclic (ZMod q) N)
    (x y : ι → Negacyclic ℤ N) :
    syndrome a (x + y) = syndrome a x + syndrome a y := by
  simp only [syndrome, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem syndrome_extend (a : Fin m → Negacyclic (ZMod q) N)
    (g : Fin w → Negacyclic (ZMod q) N) (t : Columns (Negacyclic ℤ N) m w)
    (z : Fin w → Negacyclic ℤ N) :
    syndrome (publicRow a g (residues q t)) (extend t z) = syndrome g z := by
  have h (i) : reduce N q (extend t z i) =
      extend (residues q t) (fun j ↦ reduce N q (z j)) i := by
    cases i <;> simp [extend, residues, map_sum]
  simp only [syndrome, h]
  exact publicRow_extend _ _ _ _

/-- Exact correctness, with no norm, distribution, or success-probability hypotheses. -/
theorem samplePre_correct (a : Fin m → Negacyclic (ZMod q) N)
    (g : Fin w → Negacyclic (ZMod q) N) (t : Columns (Negacyclic ℤ N) m w)
    (u : Negacyclic (ZMod q) N) (p : Fin m ⊕ Fin w → Negacyclic ℤ N)
    (z : Fin w → Negacyclic ℤ N)
    (hz : syndrome g z = u - syndrome (publicRow a g (residues q t)) p) :
    syndrome (publicRow a g (residues q t)) (p + extend t z) = u := by
  rw [syndrome_add, syndrome_extend, hz, add_sub_cancel]

/-- The integer output is a preimage for the coefficient system of `gaussPreimage`. -/
theorem syndrome_coeffs {ι : Type} [Fintype ι] (a : ι → Negacyclic (ZMod q) N)
    (x : ι → Negacyclic ℤ N) :
    rowRot a *ᵥ (fun ij ↦ ((x ij.1).coeffs ij.2 : ZMod q)) = (syndrome a x).coeffs :=
  rowRot_mulVec a fun i ↦ reduce N q (x i)

end SigabaNeo.Lattices.Trapdoor.MP12

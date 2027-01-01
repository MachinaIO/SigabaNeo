import SigabaNeoStd.Lattices.Gadget
import SigabaNeoStd.Lattices.Trapdoor.MP12.Basic

/-! The same integer preimage serves every public CRT tower. -/

namespace SigabaNeo.Lattices.Trapdoor.MP12.DoubleCRT

open Cslib SigabaNeo.Lattices.RingMatrix

variable {P D N m : ℕ}

/-- Tower-major columns, with the digit index varying fastest. -/
def row (q : Fin P → ℕ) (b D N : ℕ) (i : Fin P) (j : Fin (P*D)) :
    Negacyclic (ZMod (q i)) N :=
  if gadgetRow P D j = i then (b : Negacyclic (ZMod (q i)) N) ^ (gadgetBit P D j).val else 0

theorem row_syndrome (q : Fin P → ℕ) (b : ℕ) (i : Fin P)
    (z : Fin (P*D) → Negacyclic ℤ N) :
    syndrome (row q b D N i) z =
      ∑ j : Fin D, (b : Negacyclic (ZMod (q i)) N)^j.val *
        reduce N (q i) (z (finProdFinEquiv (i,j))) := by
  unfold syndrome
  rw [← (finProdFinEquiv (m := P) (n := D)).sum_comp, Fintype.sum_prod_type]
  simp only [row, gadgetRow, gadgetBit, Equiv.symm_apply_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- Each residual is sampled in its own tower. The extension and addition
are performed once over the integers, independently of the public basis. -/
theorem samplePre (q : Fin P → ℕ) (b : ℕ)
    (a : (i : Fin P) → Fin m → Negacyclic (ZMod (q i)) N)
    (t : Columns (Negacyclic ℤ N) m (P*D))
    (u : (i : Fin P) → Negacyclic (ZMod (q i)) N)
    (p : Fin m ⊕ Fin (P*D) → Negacyclic ℤ N)
    (z : Fin (P*D) → Negacyclic ℤ N)
    (hz : ∀ i, (∑ j : Fin D, (b : Negacyclic (ZMod (q i)) N)^j.val *
      reduce N (q i) (z (finProdFinEquiv (i,j)))) =
        u i - syndrome (publicRow (a i) (row q b D N i) (residues (q i) t)) p) :
    ∀ i, syndrome (publicRow (a i) (row q b D N i) (residues (q i) t))
      (p + extend t z) = u i := by
  intro i
  apply samplePre_correct
  rw [row_syndrome, hz]

end SigabaNeo.Lattices.Trapdoor.MP12.DoubleCRT

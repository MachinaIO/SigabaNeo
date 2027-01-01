import SigabaNeoStd.Lattices.Homomorphic.Gadget

/-! # Applying a gadget to vectors and correcting a syndrome -/

namespace SigabaNeo.Lattices.GadgetDigits

open Matrix

variable {R ρ ι : Type*} [CommRing R] {k : ℕ} (D : GadgetDigits R k)

/-- Apply one copy of the gadget to each row. -/
def composeVec (z : ρ × Fin k → R) : ρ → R := fun i => ∑ c, D.g c * z (i, c)

def decomposeVec (y : ρ → R) : ρ × Fin k → R := fun ic => D.d (y ic.1) ic.2

theorem compose_decompose (y : ρ → R) : D.composeVec (D.decomposeVec y) = y :=
  funext fun i => D.recompose (y i)

variable [Fintype ρ] [DecidableEq ρ]

theorem gadget_mulVec (z : ρ × Fin k → R) :
    (gadgetOf D id Function.injective_id).G *ᵥ z = D.composeVec z := by
  funext i
  simp only [Matrix.mulVec, dotProduct, gadgetOf, Matrix.of_apply, composeVec,
    Fintype.sum_prod_type, id, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

variable [Fintype ι] {A : Matrix ρ ι R} {X : Matrix ι (ρ × Fin k) R}

theorem trap_mulVec (hx : A * X = (gadgetOf D id Function.injective_id).G)
    (z : ρ × Fin k → R) : A *ᵥ (X *ᵥ z) = D.composeVec z := by
  rw [Matrix.mulVec_mulVec, hx, D.gadget_mulVec]

/-- Convert a gadget trapdoor into a right inverse by decomposing the requested syndrome. -/
def correction (T : Matrix ι (ρ × Fin k) R) (v : ρ → R) : ι → R :=
  T *ᵥ D.decomposeVec v

theorem mulVec_correction (hx : A * X = (gadgetOf D id Function.injective_id).G)
    (v : ρ → R) : A *ᵥ D.correction X v = v :=
  (D.trap_mulVec hx _).trans (D.compose_decompose v)

theorem correct (hx : A * X = (gadgetOf D id Function.injective_id).G)
    (p : ι → R) {u : ρ → R} {z : ρ × Fin k → R}
    (hz : D.composeVec z = u - A *ᵥ p) : A *ᵥ (p + X *ᵥ z) = u := by
  rw [Matrix.mulVec_add, D.trap_mulVec hx, hz, add_sub_cancel]

end SigabaNeo.Lattices.GadgetDigits

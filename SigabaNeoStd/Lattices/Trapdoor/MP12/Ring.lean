import SigabaNeoStd.Lattices.Trapdoor.MP12.Gap

/-!
# Coefficient order and ring equations

The same matrix acts on the perturbation and the output. Public syndromes
are computed modulo q. Dot products defining the covariance are over the
unreduced integer lift. A gadget equation for a polynomial is an independent
positional equation for each coefficient.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open SigabaNeo.Lattices.RingMatrix

open scoped ENNReal
noncomputable section

open Cslib Matrix Cslib.Probability

variable {N q w b ℓ : ℕ} {s g : ℝ}
variable {ρ ι κ : Type} [Fintype ρ] [Fintype ι] [Fintype κ] {R : Type} [CommRing R]

def coeffOrder (u : ρ → Negacyclic R N) : Fin (flatRows ρ N) → R :=
  flatVec u ∘ (Fintype.equivFin _).symm

def asPolys (v : Fin (flatRows ι N) → R) : ι → Negacyclic R N :=
  fun i ↦ .ofCoeffs fun j ↦ v (Fintype.equivFin _ (i, j))

@[simp] theorem asPolys_coeffOrder (u : ι → Negacyclic R N) : asPolys (coeffOrder u) = u := by
  ext i j
  simp [asPolys, coeffOrder, flatVec]

@[simp] theorem coeffOrder_asPolys (v : Fin (flatRows ι N) → R) :
    coeffOrder (asPolys (ι := ι) (N := N) v) = v := by
  funext i
  simp [asPolys, coeffOrder, flatVec]

theorem coeffOrder_inj : Function.Injective (coeffOrder (ρ := ρ) (R := R) (N := N)) :=
  Function.LeftInverse.injective asPolys_coeffOrder

theorem flatFin_mul (A : Matrix ρ ι (Negacyclic R N)) (v : Fin (flatRows ι N) → R) :
    flatFin A *ᵥ v = coeffOrder (A *ᵥ asPolys v) := by
  rw [flatFin, submatrix_mulVec_equiv, coeffOrder, ← flat_mulVec]
  rfl

def readMod (q : ℕ) (v : ZV (flatRows ι N)) : ι → Negacyclic (ZMod q) N :=
  fun i ↦ reduce N q (asPolys v i)

theorem ringSyn (A : Matrix ρ ι (Negacyclic (ZMod q) N)) (v : ZV (flatRows ι N)) :
    syn (flatFin A) v = coeffOrder (A *ᵥ readMod q v) := flatFin_mul A _

theorem readMod_mul (X : Matrix ι κ (Negacyclic ℤ N)) (z : ZV (flatRows κ N)) :
    readMod q (flatFin X *ᵥ z) = X.map (reduce N q) *ᵥ readMod q z := by
  unfold readMod
  rw [flatFin_mul, asPolys_coeffOrder]
  funext i
  exact (reduce N q).map_mulVec X (asPolys z) i

/-- The argument describes the layout of the gadget columns in the ring matrix. -/
def digitOrder (N : ℕ) (e : ρ × Fin w ≃ κ) :
    Fin (flatRows ρ N) × Fin w ≃ Fin (flatRows κ N) where
  toFun x :=
    let v := (Fintype.equivFin (ρ × Fin N)).symm x.1
    Fintype.equivFin _ (e (v.1, x.2), v.2)
  invFun x :=
    let v := (Fintype.equivFin (κ × Fin N)).symm x
    (Fintype.equivFin _ ((e.symm v.1).1, v.2), (e.symm v.1).2)
  left_inv x := by simp
  right_inv x := by simp

theorem ringRepresents {A : Matrix ρ ι (Negacyclic (ZMod q) N)}
    {X : Matrix ι κ (Negacyclic ℤ N)} (e : ρ × Fin w ≃ κ)
    (he : ∀ v i j, ((A *ᵥ (X.map (reduce N q) *ᵥ v)) i).coeffs j =
      ∑ c : Fin w, (b : ZMod q)^c.val * (v (e (i,c))).coeffs j) :
    Represents (flatFin A) (flatFin X) (gadget q b (digitOrder N e)) := by
  intro z
  rw [ringSyn, readMod_mul]
  funext t
  simp only [coeffOrder, Function.comp_apply, flatVec, he, gadget, Digits.total, Int.cast_sum,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rfl

/-- The actual short matrix is used in the perturbation, even when the
public trapdoor relation is stated over the residue ring. -/
theorem ringRepresents_lift [NeZero q] {A : Matrix ρ ι (Negacyclic (ZMod q) N)}
    {X : Matrix ι κ (Negacyclic (ZMod q) N)} (e : ρ × Fin w ≃ κ)
    (he : ∀ v i j, ((A *ᵥ (X *ᵥ v)) i).coeffs j =
      ∑ c : Fin w, (b : ZMod q)^c.val * (v (e (i,c))).coeffs j) :
    Represents (flatFin A) (flatFin (liftMat X)) (gadget q b (digitOrder N e)) := by
  apply ringRepresents
  rw [liftMat_reduce]
  exact he

variable [NeZero q]
variable (A : Matrix ρ ι (Negacyclic (ZMod q) N)) (X : Matrix ι κ (Negacyclic ℤ N))
  (h : Gap (realM (flatFin X)) s g) (pr : Profile q b w g ℓ) (e : ρ × Fin w ≃ κ)
  (u : ρ → Negacyclic (ZMod q) N)

def ringSample :=
  (samplePre (flatFin A) (flatFin X) h (sampleG pr (digitOrder N e)) (coeffOrder u)).map
    (readMod (ι := ι) (N := N) q)

def ringIdeal (A : Matrix ρ ι (Negacyclic (ZMod q) N)) (s : ℝ) (hs : 0 < s)
    (u : ρ → Negacyclic (ZMod q) N) : PMF (ι → Negacyclic (ZMod q) N) :=
  ((cosetGauss (flatFin A) (coeffOrder u) s hs).getD (PMF.pure 0)).map (readMod q)

theorem ringSample_correct
    (hx : Represents (flatFin A) (flatFin X) (gadget q b (digitOrder N e))) {z}
    (hz : z ∈ (ringSample A X h pr e u).support) : A *ᵥ z = u := by
  obtain ⟨x, hx', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  apply coeffOrder_inj
  rw [← ringSyn]
  exact samplePre_mem hx h (sampleG_law pr _) (coeffOrder u) hx'

theorem ringSample_close
    (hx : Represents (flatFin A) (flatFin X) (gadget q b (digitOrder N e))) :
    CloseTo (ringSample A X h pr e u) (ringIdeal A s h.s_pos u)
      (ENNReal.ofReal (preError ℓ (flatRows κ N))) := by
  obtain ⟨d, hd, ht⟩ := (radix_preimage pr (digitOrder N e) hx h (coeffOrder u)).2
  rw [ringIdeal, hd, Option.getD_some]
  exact ht.map _


end
end SigabaNeo.Lattices.Trapdoor.MP12

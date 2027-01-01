import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Gram
import SigabaNeoStd.Lattices.GPU.Trapdoor.Iteration

/-!
# Two-limb products in the perturbation test

A conjugate product includes the contiguous bottom of the proposal as
the addend. Every refinement multiplies the digit planes by the same
pair of transformed Gram matrices.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform

open SigabaNeo.Lattices.RingMatrix (reduce)

open Cslib Matrix SigabaNeo.Lattices.Trapdoor.MP12
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile
noncomputable section

open Profile
open scoped Matrix
variable {w p b : ℕ}

/-- Read a coefficient in the flattened word order of the reconstruction kernels. -/
def limbAt (v : Fin w → Negacyclic (ZMod p) 1024) (i : Fin (flatRows (Fin w) 1024)) :=
  (coeffOrder v i).val

theorem limbAt_read [NeZero p] (v : ZV (flatRows (Fin w) 1024)) (i) :
    limbAt (readMod p v) i = Lifting.limb p (v i) := by
  unfold limbAt Lifting.limb
  rw [← ZMod.val_intCast, Int.toNat_natCast]
  change (((v (Fintype.equivFin _ ((Fintype.equivFin (Fin w × Fin 1024)).symm i))) : ZMod p)).val =
    _
  rw [Equiv.apply_symm_apply]

section Products
variable [Fact p.Prime] (tab : Table p) (t : Secret w)

/-- Reversal reads the conjugate without a copy. The additive operand
is the lower block of the transformed proposal. -/
def imageLimb (v : Generated.Coordinates w) :=
  let u := readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) p v
  limbAt fun j : Fin w ↦ tab.restore fun s ↦
    Table.inner (fun i ↦ secretSlot t tab j i s.rev)
      (fun i ↦ tab.transform (u (.inl i)) s) (tab.transform (u (.inr j)) s)

theorem imageLimb_eq (v : Generated.Coordinates w) (i) :
    imageLimb tab t v i = Lifting.limb p (((flatFin (rowX t))ᵀ *ᵥ v) i) := by
  rw [← limbAt_read, ← adjoint_flat, readMod_mul]
  refine congrArg (fun u ↦ limbAt u i) ?_
  funext j
  refine Eq.trans ?_ (tab.restore_transform _)
  apply congrArg tab.restore
  funext s
  simp only [secretSlot, tab.inner_eq (by decide : 136 ≤ 196), tab.reversed, tab.transform_at,
    adjoint_mul, map_add, map_sum, map_mul]

/-- The same cached key is used for all eleven columns of the product. -/
def planeLimb (cache : Fin w → Fin w → Fin 1024 → ZMod p) (v : ZV (flatRows (Fin w) 1024)) :=
  let u := readMod (ι := Fin w) (N := 1024) p v
  limbAt fun j : Fin w ↦ tab.restore fun s ↦
    Table.inner (fun k ↦ cache j k s) (fun k ↦ tab.transform (u k) s) 0

theorem planeLimb_eq (hw : w ≤ 60) {cache : Fin w → Fin w → Fin 1024 → ZMod p}
    (hc : ∀ j k, cache j k = tab.transform (reduce 1024 p (gram t j k)))
    (v : ZV (flatRows (Fin w) 1024)) (i) :
    planeLimb tab cache v i =
      Lifting.limb p ((((flatFin (rowX t))ᵀ * flatFin (rowX t)) *ᵥ v) i) := by
  rw [← limbAt_read, ← gram_flat, readMod_mul]
  refine congrArg (fun u ↦ limbAt u i) ?_
  funext j
  refine Eq.trans ?_ (tab.restore_transform _)
  apply congrArg tab.restore
  funext s
  simp only [hc, tab.inner_eq (show w ≤ 196 by omega), add_zero, tab.transform_at,
    mulVec, dotProduct, map_apply, map_sum, map_mul]

end Products

variable (t : Secret w) (v : Generated.Coordinates w)

def firstImage (b : ℕ) (i : Fin (flatRows (Fin w) 1024)) : ℤ :=
  Recovery.recover (imageLimb mainTable t (Lifting.storedLow b 2013265921 v) i)
    (imageLimb auxTable t (Lifting.storedLow b 1811939329 v) i)

def secondImage (b : ℕ) (i : Fin (flatRows (Fin w) 1024)) : ℤ :=
  if Lifting.components b = 1 then 0 else
    Recovery.recover (imageLimb mainTable t (Lifting.storedHigh b 2013265921 v) i)
      (imageLimb auxTable t (Lifting.storedHigh b 1811939329 v) i)

theorem firstImage_eq (b : ℕ) : firstImage t v b = Lifting.first b (flatFin (rowX t)) v := by
  funext i
  simp only [firstImage, imageLimb_eq]
  rfl

theorem secondImage_eq (b : ℕ) : secondImage t v b = Lifting.second b (flatFin (rowX t)) v := by
  funext i
  simp only [secondImage, imageLimb_eq]
  rfl

def plane (a : ℕ → ZV (flatRows (Fin w) 1024)) (i : Fin (flatRows (Fin w) 1024)) (j : ℕ) :=
  Recovery.recover (planeLimb mainTable (gramSlot t) (Planes.residues a j 2013265921) i)
    (planeLimb auxTable (auxiliary t) (Planes.residues a j 1811939329) i)

variable {t} {key : Public w} (h : Generated b key t)

include h in
theorem plane_eq : plane t = Planes.recovered (flatFin (rowX t)) := by
  have ht := (generated_row (η := 2) (b := b) h.generated.choose_spec).2
  funext a i j
  rw [plane, planeLimb_eq mainTable t h.digits (gramSlot_eq t),
    planeLimb_eq auxTable t h.digits (auxiliary_eq ht)]
  rfl

end
end SigabaNeo.Lattices.GPU.Trapdoor.Transform

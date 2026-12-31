import SigabaNeoStd.Lattices.GPU.Trapdoor.Scripts

/-!
# Coefficient arrays of the finite sampler

The first permutation translates the physical, polynomial-major indexing
into the coefficient order of the ring library. The second one transposes
the gadget columns from coefficient-major draws to digit-major storage.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Profile
open Geometric

variable {a k w b : ℕ}

def arrayLaw (order : Fin a × Fin w ≃ Fin k) (p : Fin a → PMF (Option (ZV w))) :
    PMF (Option (ZV k)) :=
  (together p).map (Option.map (blocks order))

theorem arrayLaw_close (order : Fin a × Fin w ≃ Fin k) {p : Fin a → PMF (Option (ZV w))}
    {d : Fin a → PMF (ZV w)} {δ : ℝ≥0∞} (hp : ∀ i, CloseTo (p i) ((d i).map some) δ) :
    CloseTo (arrayLaw order p) (((vector d).map (blocks order)).map some) (a * δ) := by
  have h := (together_close hp).map (Option.map (blocks order))
  rw [arrayLaw, PMF.map_comp]
  rw [PMF.map_comp] at h
  exact h

theorem arrayLaw_support {order : Fin a × Fin w ≃ Fin k} {p : Fin a → PMF (Option (ZV w))}
    {z : ZV k} (h : some z ∈ (arrayLaw order p).support) :
    ∃ y, blocks order y = z ∧ ∀ i, some (y i) ∈ (p i).support := by
  obtain ⟨o, ho, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  cases o with
  | none => cases he
  | some y => exact ⟨y, Option.some.inj he, together_support ho⟩

/-- The CUDA array is contiguous in the order left polynomials, then
gadget polynomials, with each polynomial in coefficient order. -/
def outputOrder (w : ℕ) :
    Fin ((136+w)*1024) ≃ Fin (flatRows (Fin 136 ⊕ Fin w) 1024) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Fintype.equivFin _))

/-- Eight consecutive warps fill a ring element. -/
def whiteOrder (w : ℕ) :
    Fin ((136+w)*8) × Fin 128 ≃ Fin (flatRows (Fin 136 ⊕ Fin w) 1024) :=
  finProdFinEquiv.trans ((finCongr (show (136+w)*8*128 = (136+w)*1024 by omega)).trans
    (outputOrder w))

def whiteLaw (w : ℕ) (hb : 2 ≤ b) : PMF (Option (Generated.Coordinates w)) :=
  arrayLaw (whiteOrder w) fun _ ↦ whiteStream hb

theorem whiteLaw_bound {hb : 2 ≤ b} {p : Generated.Coordinates w}
    (hp : some p ∈ (whiteLaw w hb).support) (i) :
    |(p i:ℝ)| ≤ 8 * S b := by
  obtain ⟨y, rfl, hy⟩ := arrayLaw_support hp
  rw [blocks_apply]
  exact whiteStream_bound (hy _) _

def columnLaw (p : Profile 2013265921 b w (G b) 0) (v : ZMod 2013265921) :=
  (gadgetScript p v).run (columnWords b w)

theorem columnLaw_close (p : Profile 2013265921 b w (G b) 0) (hw : w ≤ 60)
    (v : ZMod 2013265921) :
    CloseTo (columnLaw p v) ((p.sample v).map some) (1/2^165) := by
  have hr := (gadgetScript p v).reserve (n := 576 + 8*w) (t := 24)
    (words := columnWords b w) le_rfl
  refine (hr.close ((gadgetPlan_models p v).gadget_close hw)).mono ?_
  have h : ((576 + 8*w:ℕ):ℝ≥0∞) ≤ 1056 := by
    exact_mod_cast (show 576 + 8*w ≤ 1056 by omega)
  refine le_trans (add_le_add le_rfl (pow_le_pow_left' (mul_le_mul_of_nonneg_right h zero_le) 25)) ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul]

def digitLaw (p : Profile 2013265921 b w (G b) 0)
    (v : Fin (flatRows Unit 1024) → ZMod 2013265921) :=
  arrayLaw (digitOrder 1024 (Equiv.punitProd (Fin w))) fun i ↦ columnLaw p (v i)

theorem digitLaw_support (p : Profile 2013265921 b w (G b) 0)
    {v : Fin (flatRows Unit 1024) → ZMod 2013265921} {z : ZV (flatRows (Fin w) 1024)}
    (hz : some z ∈ (digitLaw p v).support) :
    SigabaNeo.Lattices.Trapdoor.MP12.gadget 2013265921 b (digitOrder 1024 (Equiv.punitProd (Fin w))) z = v ∧
      ∀ j, |(z j:ℝ)| ≤ 64 * G b := by
  obtain ⟨y, rfl, hy⟩ := arrayLaw_support hz
  have hc := fun i ↦ gadgetPlan_reach p (v := v i) (z := y i)
    ((gadgetScript p (v i)).reach _ (hy i))
  rw [gadget_blocks]
  exact ⟨funext fun i ↦ (hc i).1, fun j ↦ by rw [blocks_apply]; exact (hc _).2 _⟩

variable {A : Public w} {t : Secret w} (h : Generated b A t)

theorem whiteLaw_close :
    CloseTo (whiteLaw w h.base) (h.budget.1.white.map some) (((136+w)*8:ℕ) * (1/2^168)) := by
  have hc := arrayLaw_close (whiteOrder w) (fun _ ↦ whiteStream_close h.base)
  rw [vector_blocks] at hc
  exact hc

theorem digitLaw_close (v : Fin (flatRows Unit 1024) → ZMod 2013265921) :
    CloseTo (digitLaw (widths h.base h.cover) v) ((h.drawDigits v).map some)
      (1024 * (1/2^165)) := by
  have hc := arrayLaw_close (digitOrder 1024 (Equiv.punitProd (Fin w)))
    (fun i ↦ columnLaw_close (widths h.base h.cover) h.digits (v i))
  apply hc.mono
  simp [flatRows]

end
end SigabaNeo.Lattices.GPU.Trapdoor

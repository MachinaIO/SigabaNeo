import SigabaNeoStd.Lattices.GPU.Trapdoor.Layout

/-!
# Public keys in device order

The GPU publishes canonical words of the transformed row. The ordering
is the left polynomials followed by the gadget polynomials, then the
physical slot within a tile. Failure exposes no row.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open Profile Hardware Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
namespace Layout

set_option synthInstance.maxSize 2048

variable {w : ℕ}

abbrev PublicWords (w : ℕ) := Fin ((136+w)*1024) → Fin 2013265921

/-- The two-sided inverse follows from the inverse NTT and equal finite dimensions. -/
def tile : Target ≃ (Fin 1024 → ZMod 2013265921) :=
  Equiv.ofBijective mainTable.transform
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Function.LeftInverse.injective mainTable.restore_transform,
        Fintype.card_congr Negacyclic.coeffsEquiv⟩)

theorem restore_tile (x : Fin 1024 → ZMod 2013265921) :
    mainTable.restore x = tile.symm x := by
  calc
    _ = mainTable.restore (tile (tile.symm x)) := congrArg _ (tile.apply_symm_apply x).symm
    _ = _ := mainTable.restore_transform _

def publicOrder (w : ℕ) : Public w ≃ PublicWords w :=
  (finSumFinEquiv.arrowCongr tile).trans <|
    (Equiv.curry _ _ _).symm.trans <|
      finProdFinEquiv.arrowCongr (ZMod.finEquiv 2013265921).toEquiv.symm

theorem publicOrder_at (a : Public w) (i : Fin 136 ⊕ Fin w) (s : Fin 1024) :
    (publicOrder w a (finProdFinEquiv (finSumFinEquiv i, s))).val =
      (mainTable.transform (a i) s).val := by
  change ((mainTable.transform (a (finSumFinEquiv.symm
    (finProdFinEquiv.symm (finProdFinEquiv (finSumFinEquiv i, s))).1))
    (finProdFinEquiv.symm (finProdFinEquiv (finSumFinEquiv i, s))).2)).val = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The canonical words agree with the actual transformed tiles without
an inverse and a second forward launch. -/
theorem readKey_words (b : ℕ) (a : Left 1024 136 2013265921) (t : Secret w)
    (i : Fin 136 ⊕ Fin w) (s : Fin 1024) :
    (publicOrder w (readKey b a t).1 (finProdFinEquiv (finSumFinEquiv i, s))).val =
      (publicSlots b a t i s).val := by
  rw [publicOrder_at]
  simp only [readKey, restore_tile]
  exact congrArg (fun z ↦ (z s : ZMod 2013265921).val) (tile.apply_symm_apply _)

def published (b w : ℕ) (v : ByteArray) : Option (PublicWords w) :=
  ((trapGen b w v).map Prod.fst).map (publicOrder w)

theorem published_uniform (b : ℕ) (hw : w ≤ 60) :
    CloseTo ((uniformCoinBytes (8*keyWords w)).map (published b w))
      ((PMF.uniformOfFintype (PublicWords w)).map some) (2^131 : ℝ≥0∞)⁻¹ := by
  have h := (public_uniform b hw).map (Option.map (publicOrder w))
  rw [← PMF.uniformOfFintype_map_equiv (publicOrder w), PMF.map_comp]
  unfold published
  simpa only [PMF.map_comp, Function.comp_def, Option.map_some] using h

end Layout

end
end SigabaNeo.Lattices.GPU.Trapdoor

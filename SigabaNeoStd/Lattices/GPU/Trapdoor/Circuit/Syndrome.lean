import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Rows

/-!
# Residual syndrome for a given perturbation

The public row arrives in the same order as the key generator's
output. A single inverse NTT converts the slot products to the
coefficient residues needed by the gadget sampler.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open Cslib Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Word Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {w b : ℕ} {r : C.Input} {a : Public w} {x : Generated.Coordinates w}

abbrev PublicPort (C : Context) (w : ℕ) := Word C ((32*1024)*w + (32*1024)*136)

def publicSlot (v : PublicPort C w) : Fin 136 ⊕ Fin w → Tile C
  | .inl i => select (.refl _) (v.slice 0 ((32*1024)*136)) i
  | .inr j => select (.refl _) (v.slice ((32*1024)*136) ((32*1024)*w)) j

theorem publicSlot_eq {v : PublicPort C w} (hv : v.bits r = publicBits a)
    (i : Fin 136 ⊕ Fin w) : (publicSlot v i).bits r = tile mainTable (a i) := by
  cases i with
  | inl i =>
    have he := congrArg (fun z ↦ BitVec.extractLsb' 0 ((32*1024)*136) z) hv
    rw [publicBits, BitVec.extractLsb'_append_eq_right, ← Word.bits_slice] at he
    exact selected mainTable _ he i
  | inr i =>
    have he := congrArg (fun z ↦ BitVec.extractLsb' ((32*1024)*136) ((32*1024)*w) z) hv
    rw [publicBits, BitVec.extractLsb'_append_eq_left, ← Word.bits_slice] at he
    exact selected mainTable _ he i

def rowProduct (v : PublicPort C w) (y : Rows C (136+w)) : Tile C :=
  v.share (rowTransforms finSumFinEquiv mainTable y) fun k d ↦
    inverseTile mainTable (productTile 2013265921 (136+w)
      (fun i ↦ publicSlot k (finSumFinEquiv.symm i)) (select (.refl _) d))

theorem rowProduct_eq {v : PublicPort C w} {y : Rows C (136+w)}
    (hv : v.bits r = publicBits a) (hy : y.bits r = rowBits finSumFinEquiv x)
    (hx : ∀ i, |x i| < 2^63) :
    (rowProduct v y).bits r = coefficients ((oneRow a *ᵥ readMod 2013265921 x) ()) := by
  unfold rowProduct
  apply Word.share_eq
  intro D s k d hk hd
  have ht := hd.trans (rowTransforms_eq _ mainTable hy hx)
  let f := readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) 2013265921 x
  have hd' (i : Fin (136+w)) :
      (select (.refl _) d i).bits s = tile mainTable (f (finSumFinEquiv.symm i)) := by
    have he := selected mainTable _ ht (finSumFinEquiv.symm i)
    rw [select, Equiv.apply_symm_apply] at he
    exact he
  apply inverseTile_eq
  change _ = tile _ (∑ i, a i * f i)
  rw [← Equiv.sum_comp finSumFinEquiv.symm (fun i ↦ a i * f i)]
  exact productTile_eq mainTable (fun i ↦ publicSlot_eq (hk.trans hv) _) hd'

def residual (v : PublicPort C w) (y : Rows C (136+w)) (target : Tile C) : Tile C :=
  target.share (rowProduct v y) fun u p ↦
    collect32 (fun i ↦ Rns.subMod 2013265921 (readDword u i) (readDword p i)) 1024

theorem residual_eq {v : PublicPort C w} {y : Rows C (136+w)} {target : Tile C} {u : Target}
    (hv : v.bits r = publicBits a) (hy : y.bits r = rowBits finSumFinEquiv x)
    (hu : target.bits r = coefficients u) (hw : w ≤ 60)
    (hx : ∀ i, |x i| ≤ Lifting.proposal b) :
    (residual v y target).bits r = coefficients (u - Transform.ap b a x) := by
  unfold residual
  apply Word.share_eq
  intro D s l d hl hd
  have hp := hd.trans (rowProduct_eq hv hy
    (fun i ↦ (hx i).trans_lt ((Lifting.proposal_fits b).trans_lt (by decide))))
  rw [Transform.ap_eq hx hw]
  apply store
  intro i hi
  rw [Negacyclic.coeffs_sub, Pi.sub_apply]
  exact minus mainTable (load mainTable (hl.trans hu) _ hi) (load mainTable hp _ hi)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

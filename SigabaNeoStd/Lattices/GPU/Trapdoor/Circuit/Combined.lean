import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Gram

/-!
# Recovering coefficients of the two inverse transforms

The same signed CRT circuit reconstructs a block of the image and each
of the eleven inputs to the refinement carry chain.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {w p : ℕ} {t : Secret w} {u : DigitVector w}

def combineLimbs (lo hi : Tiles C w) : Rows C w :=
  lo.share hi fun a d ↦
    buildRows (.refl _) fun i j ↦ reconstruct
      (readDword (select (.refl _) a i) j) (readDword (select (.refl _) d i) j)

private theorem residue (p : ℕ) [NeZero p] (z : ℤ) :
    (z : ZMod p).val = (z % p).toNat := by
  rw [← ZMod.val_intCast, Int.toNat_natCast]

theorem combineLimbs_eq {lo hi : Tiles C w}
    (hl : lo.bits r = limbBits 2013265921 u) (hh : hi.bits r = limbBits 1811939329 u)
    (hu : ∀ i, |u i| ≤ 2^59) :
    (combineLimbs lo hi).bits r = rowBits (.refl _) u := by
  unfold combineLimbs
  apply Word.share_eq
  intro D s a d ha hd
  apply buildRows_eq
  intro i j
  rw [reconstruct_eq (ZMod.val_lt (n := 2013265921) _)
    (ZMod.val_lt (n := 1811939329) _)
    (limb_at mainTable (ha.trans hl) i j) (limb_at auxTable (hd.trans hh) i j),
    residue, residue]
  exact congrArg (BitVec.ofInt 64) (Recovery.recover_of_le (hu _))

def imageCore (key aux : Tiles C (w*136)) (y : Rows C (136+w)) : Rows C w :=
  combineLimbs (imageTiles mainTable key y) (imageTiles auxTable aux y)

theorem imageCore_eq {key aux : Tiles C (w*136)} {y : Rows C (136+w)}
    {v : Generated.Coordinates w} (hk : key.bits r = secretBits t)
    (hd : aux.bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t))
    (hy : y.bits r = rowBits finSumFinEquiv v) (hv : ∀ i, |v i| < 2^63)
    (hm : ∀ i, |((flatFin (rowX t))ᵀ *ᵥ v) i| ≤ 2^59) :
    (imageCore key aux y).bits r = rowBits (.refl _) ((flatFin (rowX t))ᵀ *ᵥ v) :=
  combineLimbs_eq (imageTiles_eq mainTable hk hy hv) (imageTiles_eq auxTable hd hy hv) hm

section Product

variable [Fact p.Prime] (tab : Table p)

def applyGram (g : Cache C w) (y : Rows C w) : Tiles C w :=
  g.share (rowTransforms (.refl _) tab y) fun a d ↦
    tabulate w fun j ↦ inverseTile tab
      (productTile p w (fun i ↦ select finProdFinEquiv a (j,i)) (select (.refl _) d))

set_option maxRecDepth 3500 in
theorem applyGram_eq {g : Cache C w} {y : Rows C w}
    (hg : g.bits r = tiles tab finProdFinEquiv (gramLimb p t))
    (hy : y.bits r = rowBits (.refl _) u) (hu : ∀ i, |u i| < 2^63) :
    (applyGram tab g y).bits r = limbBits p
      (((flatFin (rowX t))ᵀ * flatFin (rowX t)) *ᵥ u) := by
  unfold applyGram
  apply Word.share_eq
  intro D s a d ha hd
  have he := hd.trans (rowTransforms_eq _ tab hy hu)
  rw [limbBits, ← gram_flat, readMod_mul]
  apply tabulate_eq
  intro j
  apply inverseTile_eq
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact productTile_eq tab (fun i ↦ selected tab _ (ha.trans hg) (j,i)) (selected tab _ he)

end Product

def gramProduct (g ga : Cache C w) (y : Rows C w) : Rows C w :=
  combineLimbs (applyGram mainTable g y) (applyGram auxTable ga y)

theorem gramProduct_eq {b : ℕ} {pub : Public w} (h : Generated b pub t)
    {g ga : Cache C w} {y : Rows C w} (hg : g.bits r =
      tiles mainTable finProdFinEquiv (gramLimb 2013265921 t))
    (hd : ga.bits r = tiles auxTable finProdFinEquiv (gramLimb 1811939329 t))
    (hy : y.bits r = rowBits (.refl _) u) (hu : ∀ i, |u i| ≤ 2^24) :
    (gramProduct g ga y).bits r = rowBits (.refl _)
      (((flatFin (rowX t))ᵀ * flatFin (rowX t)) *ᵥ u) := by
  have hv : ∀ i, |u i| < 2^63 := fun i ↦ (hu i).trans_lt (by decide)
  exact combineLimbs_eq (applyGram_eq mainTable hg hy hv) (applyGram_eq auxTable hd hy hv)
    (fun i ↦ (Planes.gram_bound (rowBound_le h) (by decide) hu i).trans (by decide))

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

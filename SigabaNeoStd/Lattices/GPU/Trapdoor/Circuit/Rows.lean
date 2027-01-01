import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Signed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Key

/-!
# Coefficient buffers of the online sampler

The physical row order is an argument of the packing functions.
All permutations here are static. The equivalence to the abstract
coefficient order is used only in specifications and proofs.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Lattices.RingMatrix (reduce)

open Cslib Transform SigabaNeo.Lattices.Trapdoor.MP12
open SigabaNeo.Fixed.Unsigned (Word Context U64 blockAt)
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile

variable {C : Context} {n p w : ℕ} {ι : Type} {r : C.Input}

abbrev Rows (C : Context) (n : ℕ) := Word C (64*(n*1024))
abbrev RowBits (n : ℕ) := BitVec (64*(n*1024))

variable (e : ι ≃ Fin n)

def atRow (v : Rows C n) (i : ι) (j : Fin 1024) : U64 C :=
  v.atWord (finProdFinEquiv (e i,j))

def buildRows (f : ι → Fin 1024 → U64 C) : Rows C n :=
  tabulate (n*1024) fun k ↦
    let ij := finProdFinEquiv.symm k
    f (e.symm ij.1) ij.2

variable [Fintype ι]

noncomputable def coord (i : ι) (j : Fin 1024) := Fintype.equivFin _ (i,j)

noncomputable def rowBits (x : ZV (flatRows ι 1024)) : RowBits n :=
  arrayBits (n*1024) fun k ↦
    let ij := finProdFinEquiv.symm k
    BitVec.ofInt 64 (x (coord (e.symm ij.1) ij.2))

theorem buildRows_eq {f : ι → Fin 1024 → U64 C} {x : ZV (flatRows ι 1024)}
    (h : ∀ i j, (f i j).bits r = BitVec.ofInt 64 (x (coord i j))) :
    (buildRows e f).bits r = rowBits e x := by
  apply tabulate_eq
  intro k
  exact h _ _

theorem atRow_eq {v : Rows C n} {x : ZV (flatRows ι 1024)}
    (hv : v.bits r = rowBits e x) (i : ι) (j : Fin 1024) :
    (atRow e v i j).bits r = BitVec.ofInt 64 (x (coord i j)) := by
  rw [atRow, Word.atWord, Word.bits_slice, hv, rowBits]
  change blockAt 64 (arrayBits _ _) (finProdFinEquiv (e i,j)) = _
  rw [arrayBits_at]
  simp only [Equiv.symm_apply_apply]

open Profile

theorem output_row (x : Generated.Coordinates w) :
    rowBits finSumFinEquiv x =
      arrayBits ((136+w)*1024) (fun i ↦ Int64.toBitVec ((Layout.encode (some x)).x i)) := by
  simp only [Layout.encode, Int64.toBitVec_ofInt]
  rfl

variable [Fact p.Prime] (tab : Table p)

def rowTransforms (v : Rows C n) : Tiles C n :=
  bundle e fun i ↦ transform tab (fun j ↦ signedResidue p (atRow e v i j))

theorem rowTransforms_eq {v : Rows C n} {x : ZV (flatRows ι 1024)}
    (hv : v.bits r = rowBits e x) (hx : ∀ i, |x i| < 2^63) :
    (rowTransforms e tab v).bits r = tiles tab e (readMod p x) := by
  apply bundle_eq
  intro i
  apply transform_eq
  intro j
  have he := signedResidue_eq tab (atRow e v i j) r
  rw [atRow_eq e hv, signed64 (hx _)] at he
  exact he

theorem centered_at {v : Tile C} {f : Negacyclic ℤ 1024}
    (hv : v.bits r = coefficients (reduce 1024 2013265921 f)) (j : Fin 1024)
    (hf : |f.coeffs j| ≤ (1006632960:ℤ)) :
    (center 2013265921 (readDword v j)).bits r = BitVec.ofInt 64 (f.coeffs j) := by
  let x := (f.coeffs j : ZMod 2013265921).val
  have hr := (coefficient_at mainTable hv j).bits
  have hx : x < 2013265921 := ZMod.val_lt _
  rw [center_eq (by decide : 2013265921 < 2^64) hx hr]
  have he : (x:ℤ) = f.coeffs j % 2013265921 := ZMod.val_intCast _
  have h := abs_le.mp hf
  congr 1
  split <;> omega

def toAux (v : Tile C) : Tile C :=
  transform auxTable fun j ↦ signedResidue 1811939329 (center 2013265921 (readDword v j))

theorem toAux_eq {v : Tile C} {f : Negacyclic ℤ 1024}
    (hv : v.bits r = coefficients (reduce 1024 2013265921 f))
    (hf : ∀ j, |f.coeffs j| ≤ (1006632960:ℤ)) :
    (toAux v).bits r = tile auxTable (reduce 1024 1811939329 f) := by
  apply transform_eq
  intro j
  have hd := signedResidue_eq auxTable (center 2013265921 (readDword v j)) r
  rw [centered_at hv j (hf j), signed64 ((hf j).trans_lt (by decide))] at hd
  exact hd

def switchTile (v : Tile C) : Tile C :=
  (inverseTile mainTable v).share (.constant 0 0) fun a _ ↦ toAux a

theorem switchTile_eq {v : Tile C} {f : Negacyclic ℤ 1024}
    (hv : v.bits r = tile mainTable (reduce 1024 2013265921 f))
    (hf : ∀ j, |f.coeffs j| ≤ (2:ℤ)) :
    (switchTile v).bits r = tile auxTable (reduce 1024 1811939329 f) := by
  unfold switchTile
  apply Word.share_eq
  intro D s a _ ha _
  exact toAux_eq (ha.trans (inverseTile_eq mainTable hv)) (fun j ↦ (hf j).trans (by decide))

/-- The auxiliary key is derived from the primary tile of each polynomial. -/
def extendKey (v : Tiles C (w*136)) : Tiles C (w*136) :=
  bundle finProdFinEquiv fun i ↦ switchTile (select finProdFinEquiv v i)

theorem extendKey_eq {v : Tiles C (w*136)} {t : Secret w} (hv : v.bits r = secretBits t)
    (ht : ∀ i j k, |(t i j).coeffs k| ≤ (2:ℤ)) :
    (extendKey v).bits r = tiles auxTable finProdFinEquiv (keyLimb 1811939329 t) := by
  apply bundle_eq
  intro i
  exact switchTile_eq (selected mainTable _ hv i) (ht _ _)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

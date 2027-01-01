import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Digits
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Finish

/-!
# Products with the adjoint of the trapdoor

The conjugated operand reads transform slots in reverse order. The
constant diagonal and the lower block of the proposal feed the same
adder. No copy of a conjugated polynomial is required.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Lattices.RingMatrix (reduce)

open SigabaNeo.Lattices.NTT
open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {p w n : ℕ} {t : Secret w}

def adjointDot (p : ℕ) (a b : Fin n → Tile C) (add : ℕ → U64 C) : Tile C :=
  collect32 (fun j ↦ Rns.addMod (UInt64.ofNat p)
    (dot p n (fun i ↦ readDword (a i) (Fin.ofNat 1024 j).rev)
      (fun i ↦ readDword (b i) j)) (add j)) 1024

variable [Fact p.Prime] (tab : Table p)

theorem adjointDot_eq {a b : Fin n → Tile C} {add : ℕ → U64 C}
    {x y : Fin n → Negacyclic (ZMod p) 1024} {z : Negacyclic (ZMod p) 1024}
    (ha : ∀ i, (a i).bits r = tile tab (x i))
    (hb : ∀ i, (b i).bits r = tile tab (y i))
    (hz : ∀ j < 1024, Holds r (add j) (tab.transform z (Fin.ofNat 1024 j))) :
    (adjointDot p a b add).bits r = tile tab ((∑ i, conjugate (x i) * y i) + z) := by
  apply store
  intro j hj
  simp only [tab.transform_at, map_add, map_sum, map_mul]
  apply plus tab _ (hz j hj)
  apply dot_eq tab _ (fun i ↦ load tab (hb i) _ hj)
  intro i
  have h := load tab (ha i) _ (Fin.ofNat 1024 j).rev.isLt
  rw [Fin.ofNat_val_eq_self, tab.reversed] at h
  exact h

def gramTiles (v : Tiles C (w*136)) : Tiles C (w*w) :=
  bundle finProdFinEquiv fun ij : Fin w × Fin w ↦
    adjointDot 2013265921 (fun i : Fin 136 ↦ select finProdFinEquiv v (ij.1,i))
      (fun i ↦ select finProdFinEquiv v (ij.2,i))
      (fun _ ↦ .lit (if ij.1 = ij.2 then 1 else 0))

noncomputable def gramLimb (p : ℕ) (t : Secret w) (ij : Fin w × Fin w) :=
  reduce 1024 p (gram t ij.1 ij.2)

theorem gramTiles_eq {v : Tiles C (w*136)} (hv : v.bits r = secretBits t) :
    (gramTiles v).bits r = tiles mainTable finProdFinEquiv (gramLimb 2013265921 t) := by
  apply bundle_eq
  intro ij
  rw [gramLimb, gram_entry, map_add, map_sum]
  simp only [map_mul, reduce_conjugate]
  apply adjointDot_eq mainTable
    (fun i ↦ selected mainTable _ hv (ij.1,i)) (fun i ↦ selected mainTable _ hv (ij.2,i))
  intro j _
  rw [mainTable.transform_at]
  split <;> simp [Holds]
  rfl

def combineImage (key : Tiles C (w*136)) (d : Tiles C (136+w)) (j : Fin w) : Tile C :=
  adjointDot p (fun i : Fin 136 ↦ select finProdFinEquiv key (j,i))
    (fun i ↦ select finSumFinEquiv d (.inl i)) (readDword (select finSumFinEquiv d (.inr j)))

set_option maxRecDepth 3500 in
theorem combineImage_eq {key : Tiles C (w*136)} {d : Tiles C (136+w)}
    {v : (Fin 136 ⊕ Fin w) → Negacyclic (ZMod p) 1024}
    (hk : key.bits r = tiles tab finProdFinEquiv (keyLimb p t))
    (hd : d.bits r = tiles tab finSumFinEquiv v) (j : Fin w) :
    (combineImage (p := p) key d j).bits r =
      tile tab (((adjoint t).map (reduce 1024 p) *ᵥ v) j) := by
  rw [adjoint_mul]
  apply adjointDot_eq tab (x := fun i ↦ keyLimb p t (j,i)) (y := fun i ↦ v (.inl i))
    (z := v (.inr j))
  · intro i
    exact selected tab _ hk (j,i)
  · intro i
    exact selected tab _ hd (.inl i)
  · intro k h
    exact load tab (selected tab _ hd (.inr j)) k h

noncomputable def limbBits (p : ℕ) (v : DigitVector w) : TileBits w :=
  arrayBits w fun i ↦ coefficients (readMod p v i)

include tab in
theorem limb_at {u : Tiles C w} {v : DigitVector w} (h : u.bits r = limbBits p v)
    (i : Fin w) (j : Fin 1024) :
    (readDword (select (.refl _) u i) j).bits r =
      BitVec.ofNat 64 ((v (coord i j) : ZMod p).val) := by
  have hi : (select (.refl _) u i).bits r = coefficients (readMod p v i) := by
    rw [select, Word.bits_slice, h, limbBits]
    exact arrayBits_at _ _
  exact (coefficient_at tab hi j).bits

def imageTiles (key : Tiles C (w*136)) (y : Rows C (136+w)) : Tiles C w :=
  key.share (rowTransforms finSumFinEquiv tab y) fun a d ↦
    tabulate w fun j ↦ inverseTile tab (combineImage (p := p) a d j)

theorem imageTiles_eq {key : Tiles C (w*136)} {y : Rows C (136+w)}
    {v : Generated.Coordinates w} (hk : key.bits r = tiles tab finProdFinEquiv (keyLimb p t))
    (hy : y.bits r = rowBits finSumFinEquiv v) (hv : ∀ i, |v i| < 2^63) :
    (imageTiles tab key y).bits r = limbBits p ((flatFin (rowX t))ᵀ *ᵥ v) := by
  unfold imageTiles
  apply Word.share_eq
  intro D s a d ha hd
  rw [limbBits, ← adjoint_flat, readMod_mul]
  apply tabulate_eq
  intro j
  exact inverseTile_eq tab (combineImage_eq tab (ha.trans hk)
    (hd.trans (rowTransforms_eq _ tab hy hv)) j)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

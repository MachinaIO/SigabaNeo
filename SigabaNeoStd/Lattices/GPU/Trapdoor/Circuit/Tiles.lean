import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Transform

/-!
# Canonical arrays of NTT tiles

Polynomials are stored contiguously in an explicit public order.
Loading a tile recovers all 1024 primary residues, including zero slots.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open Cslib PtxSym Transform SigabaNeo.Lattices.Trapdoor.MP12
open SigabaNeo.Fixed.Unsigned (Word U64 Context blockAt)

abbrev Tiles (C : Context) (n : ℕ) := Word C ((32*1024)*n)
abbrev TileBits (n : ℕ) := BitVec ((32*1024)*n)

variable {C : Context} {n m p : ℕ} {ι : Type} {r : C.Input}

def tabulate (n : ℕ) (f : Fin n → Word C m) : Word C (m*n) :=
  Word.collectBlocks (fun i ↦ if h : i < n then f ⟨i,h⟩ else .constant _ 0) n

def arrayBits (n : ℕ) (f : Fin n → BitVec m) : BitVec (m*n) :=
  SigabaNeo.Fixed.Unsigned.pack n (fun i ↦ if h : i < n then f ⟨i,h⟩ else 0)

theorem tabulate_eq {v : Fin n → Word C m} {x : Fin n → BitVec m}
    (h : ∀ i, (v i).bits r = x i) : (tabulate n v).bits r = arrayBits n x := by
  apply SigabaNeo.Fixed.Unsigned.block_ext
  intro i hi
  rw [tabulate, arrayBits, Word.blockAt_collect _ _ _ hi, SigabaNeo.Fixed.Unsigned.blockAt_pack _ _ hi,
    dite_eq_left hi, dite_eq_left hi, h]

theorem arrayBits_at (v : Fin n → BitVec m) (i : Fin n) :
    blockAt m (arrayBits n v) i = v i := by
  rw [arrayBits, SigabaNeo.Fixed.Unsigned.blockAt_pack _ _ i.isLt, dite_eq_left i.isLt]

/-- Static wiring of one whole tile per polynomial. -/
def bundle (e : ι ≃ Fin n) (f : ι → Tile C) : Tiles C n :=
  tabulate n fun i ↦ f (e.symm i)

def select (e : ι ≃ Fin n) (v : Tiles C n) (i : ι) : Tile C :=
  v.slice ((32*1024)*(e i).val) (32*1024)

variable [Fact p.Prime] (t : Table p) (e : ι ≃ Fin n)

def tiles (x : ι → Negacyclic (ZMod p) 1024) : TileBits n :=
  arrayBits n fun i ↦ tile t (x (e.symm i))

theorem bundle_eq {v : ι → Tile C} {x : ι → Negacyclic (ZMod p) 1024}
    (h : ∀ i, (v i).bits r = tile t (x i)) :
    (bundle e v).bits r = tiles t e x :=
  tabulate_eq fun i ↦ h (e.symm i)

theorem tile_at (x : ι → Negacyclic (ZMod p) 1024) (i : ι) :
    blockAt (32*1024) (tiles t e x) (e i) = tile t (x i) := by
  rw [tiles, arrayBits_at, Equiv.symm_apply_apply]

theorem selected {v : Tiles C n}
    {x : ι → Negacyclic (ZMod p) 1024} (h : v.bits r = tiles t e x) (i : ι) :
    (select e v i).bits r = tile t (x i) := by
  rw [select, Word.bits_slice, h]
  exact tile_at t e x i

theorem read_at {v : Tiles C n} {x : ι → Negacyclic (ZMod p) 1024}
    (h : v.bits r = tiles t e x) (i : ι) (j : Fin 1024) :
    Holds r (readDword (select e v i) j) (t.transform (x i) j) := by
  have hl := load t (selected t e h i) j j.isLt
  rw [show Fin.ofNat 1024 j.val = j by
    apply Fin.ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt j.isLt]] at hl
  exact hl

/-- Decode the primary limb. The inverse transform uses the same table. -/
noncomputable def unpack (z : TileBits n) (i : ι) : Negacyclic (ZMod p) 1024 :=
  t.restore fun j ↦ (word32 (blockAt (32*1024) z (e i)) j).toNat

theorem unpack_tiles (x : ι → Negacyclic (ZMod p) 1024) : unpack t e (tiles t e x) = x := by
  funext i
  rw [unpack, tile_at, tile, packed]
  refine Eq.trans ?_ (t.restore_transform (x i))
  apply congrArg t.restore
  funext j
  rw [word32_packed _ _ j.isLt]
  simp only [show Fin.ofNat 1024 j.val = j by
    apply Fin.ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt j.isLt]]
  have hl := (t.transform (x i) j).val_lt.trans (t.small.trans (by decide : 2^31 < 2^32))
  rw [low32_ofNat hl, toNat_ofNat_lt (hl.trans (by decide)), ZMod.natCast_zmod_val]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

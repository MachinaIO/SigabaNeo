import PE.ExpLUT.GPU.Circuit.Poly

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices
open Fixed Cslib Encode
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! The layout is determined by the standard enumeration. Coefficients
are contiguous within a polynomial and little-endian within a port. -/

namespace RingSpec
variable (d : RingSpec) {C : Context}

def size (ι : Type) [Enum ι] := (Enum.list (α := ι)).length * d.degree

def port (ι : Type) [Enum ι] [DecidableEq ι] [Fintype ι] [Nonempty ι] : Width :=
  ⟨d.k * d.size ι, Nat.mul_pos d.positive (Nat.mul_pos
    (by rw [Enum.length_eq_card]; exact Fintype.card_pos) d.pos)⟩

abbrev Packed (ι : Type) [Enum ι] := BitVec (d.k * d.size ι)
abbrev Bus (ι : Type) [Enum ι] (C : Context) := Word C (d.k * d.size ι)

def slots (ι : Type) [Enum ι] [DecidableEq ι] : (ι × Fin d.degree) ≃ Fin (d.size ι) :=
  (Equiv.prodCongr (Enum.positions ι) (Equiv.refl _)).trans finProdFinEquiv

variable {ι : Type} [Enum ι] [DecidableEq ι]

theorem slots_val (i : ι) (j : Fin d.degree) :
    ((d.slots ι (i,j)).val) = j.val + d.degree * Enum.index i := by
  exact finProdFinEquiv_apply_val ((Enum.positions ι) i,j)

private def bySlot {α : Type*} (f : ι → Fin d.degree → α) (pad : α) (t : ℕ) : α :=
  if h : t < d.size ι then
    let ij := (d.slots ι).symm ⟨t,h⟩
    f ij.1 ij.2
  else pad

def pack (v : ι → d.Poly) : d.Packed ι :=
  Unsigned.pack (d.size ι) (d.bySlot (fun i j => BitVec.ofNat d.k ((v i).coeffs j).val) 0)

def unpack (v : d.Packed ι) (i : ι) : d.Poly :=
  Negacyclic.ofCoeffs fun j => d.scalar (Unsigned.blockAt d.k v (d.slots ι (i,j))).toNat

theorem at_pack (v : ι → d.Poly) (i : ι) (j : Fin d.degree) :
    (Unsigned.blockAt d.k (d.pack v) (d.slots ι (i,j))).toNat = ((v i).coeffs j).val := by
  rw [pack,Unsigned.blockAt_pack _ _ (d.slots ι (i,j)).isLt,bySlot,
    dite_eq_left (d.slots ι (i,j)).isLt]
  have h : (d.slots ι).symm ⟨(d.slots ι (i,j)).val,(d.slots ι (i,j)).isLt⟩ = (i,j) :=
    (d.slots ι).symm_apply_apply _
  simp only [h,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (ZMod.val_lt _ |>.trans d.upper)

@[simp] theorem unpack_pack (v : ι → d.Poly) : d.unpack (d.pack v) = v := by
  funext i
  apply Negacyclic.coeffs_injective
  funext j
  change d.scalar (Unsigned.blockAt d.k (d.pack v) (d.slots ι (i,j))).toNat = _
  rw [at_pack,scalar,ZMod.natCast_zmod_val]

theorem pack_injective : Function.Injective (d.pack (ι := ι)) :=
  Function.LeftInverse.injective (g := d.unpack) (fun v => d.unpack_pack v)

def packNet (v : ι → d.PolyNet C) : d.Bus ι C :=
  Word.collectBlocks (d.bySlot v d.zero) (d.size ι)

theorem packNet_eval {v : ι → d.PolyNet C} {x : ι → d.Poly} {r : C.Input}
    (h : ∀ i, d.Encodes r (v i) (x i)) :
    (d.packNet v).bits r = d.pack x := by
  apply Unsigned.block_ext (w := d.k) (n := d.size ι)
  intro t ht
  apply BitVec.eq_of_toNat_eq
  rw [packNet,Word.blockAt_collect _ _ _ ht,pack,Unsigned.blockAt_pack _ _ ht,
    bySlot,dite_eq_left ht,bySlot,dite_eq_left ht]
  simp only [BitVec.toNat_ofNat,h _ _]
  exact (Nat.mod_eq_of_lt (ZMod.val_lt _ |>.trans d.upper)).symm

def unpackNet (v : d.Bus ι C) (i : ι) : d.PolyNet C :=
  fun j => d.reduce (v.slice (d.k*(d.slots ι (i,j)).val) d.k)

theorem unpackNet_eval (v : d.Bus ι C) (r : C.Input) (i : ι) :
    d.Encodes r (d.unpackNet v i) (d.unpack (v.bits r) i) := by
  intro j
  rw [unpackNet,normalize_eval,Word.bits_slice]
  rfl

theorem read_packed {v : d.Bus ι C} {r : C.Input} {x : ι → d.Poly}
    (h : v.bits r = d.pack x) (i : ι) :
    d.Encodes r (d.unpackNet v i) (x i) := by
  have e := d.unpackNet_eval v r i
  rwa [h,unpack_pack] at e

end RingSpec

end AdvancedCryptography.ExpLUT.GPU

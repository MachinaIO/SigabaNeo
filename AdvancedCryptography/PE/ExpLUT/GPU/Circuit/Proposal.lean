import PE.ExpLUT.GPU.Circuit.Packing
import PE.ExpLUT.GPU.Circuit.Draw

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices
open Fixed Cslib Encode
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! A candidate takes one independent B-bit block per coefficient in
the standard enumeration of the short columns. Its exact law is the
existing uniform distribution on famBig. -/

namespace RingSpec
variable (d : RingSpec) {ι : Type} [Enum ι] [DecidableEq ι] {B : ℕ}

def propose (B : ℕ) (r : Tape (B*d.size ι)) (i : ι) : d.Poly :=
  Negacyclic.ofCoeffs fun j =>
    d.scalar (Unsigned.blockAt B (BitVec.ofFin r) (d.slots ι (i,j))).toNat -
      d.scalar (2^(B-1))

theorem propose_injective (hB : 2^B ≤ d.q) :
    Function.Injective (d.propose (ι := ι) B) := by
  intro r s he
  suffices (BitVec.ofFin r) = (BitVec.ofFin s) from congrArg BitVec.toFin this
  apply Unsigned.block_ext (w := B) (n := d.size ι)
  intro k hk
  obtain ⟨⟨i,j⟩,h⟩ := (d.slots ι).surjective ⟨k,hk⟩
  have eq := congrArg (fun v => Negacyclic.coeffs (v i) j) he
  simp only [propose,Negacyclic.coeffs_ofCoeffs,h,sub_left_inj] at eq
  apply BitVec.eq_of_toNat_eq
  have small (v : BitVec B) : (d.scalar v.toNat).val = v.toNat :=
    ZMod.val_natCast_of_lt (v.isLt.trans_le hB)
  exact (small _).symm.trans ((congrArg ZMod.val eq).trans (small _))

variable [Fintype ι]

theorem propose_mem (hB : 2^B ≤ d.q) (r : Tape (B*d.size ι)) :
    d.propose B r ∈ famBig d.q d.degree ι B hB := by
  let v (ij : ι × Fin d.degree) := Unsigned.blockAt B (BitVec.ofFin r) (d.slots ι ij)
  let bits (ij : ι × Fin d.degree) := (bitsEquiv B).symm (v ij).toFin
  rw [famBig,Finset.mem_map_equiv,Equiv.symm_symm,bigBox,Finset.mem_map]
  refine ⟨bits,Finset.mem_univ _,?_⟩
  funext ij
  change ((((bitsEquiv B (bits ij)).val : ℤ) - 2^(B-1) : ℤ) : ZMod d.q) =
    d.scalar (v ij).toNat - d.scalar (2^(B-1))
  simp only [bits,Equiv.apply_symm_apply,scalar]
  push_cast
  rfl

theorem propose_law (hB : 2^B ≤ d.q) :
    (Probability.PMF.uniformOfFintype (Tape (B*d.size ι))).map (d.propose (ι := ι) B) =
      Probability.PMF.uniformOfFinset (famBig d.q d.degree ι B hB) (famBig_nonempty B hB) := by
  let S := famBig d.q d.degree ι B hB
  let _ : Nonempty S := Finset.nonempty_coe_sort.mpr (famBig_nonempty B hB)
  let f : Tape (B*d.size ι) → S := fun r => ⟨d.propose B r,d.propose_mem hB r⟩
  have hi : Function.Injective f := fun _ _ h =>
    d.propose_injective (ι := ι) hB (congrArg Subtype.val h)
  have hc : Fintype.card (Tape (B*d.size ι)) = Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe,card_famBig,size,
      Enum.length_eq_card,pow_mul]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩)
  have h := Probability.PMF.uniformOfFintype_finset_map_val S
  rw [← Probability.PMF.uniformOfFintype_map_equiv e,PMF.map_comp] at h
  exact h

omit [Fintype ι] in
def proposeNet {C : Context} (B : ℕ) (z : Word C (B*d.size ι)) (i : ι) : d.PolyNet C :=
  fun j => d.difference ((z.slice (B*(d.slots ι (i,j)).val) B).slice 0 d.k)
    (d.lit (2^(B-1)))

omit [Fintype ι] in
theorem proposeNet_eval {C : Context} (hp : 0 < B) (hB : 2^B ≤ d.q)
    (z : Word C (B*d.size ι)) (r : C.Input) (i : ι) :
    d.Encodes r (d.proposeNet B z i) (d.propose B (z.bits r).toFin i) := by
  intro j
  have hc : 2^(B-1) < d.q :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hB
  let w := Unsigned.blockAt B (z.bits r) (d.slots ι (i,j))
  have small : w.toNat < d.q := w.isLt.trans_le hB
  refine d.difference_eval _ _ _ (x := d.scalar w.toNat) ?_ (d.lit_eval _ hc r)
  rw [Word.bits_slice,Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  exact (Nat.mod_eq_of_lt (small.trans d.upper)).trans
    (ZMod.val_natCast_of_lt small).symm

end RingSpec

end AdvancedCryptography.ExpLUT.GPU

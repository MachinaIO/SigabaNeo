import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Gram
import SigabaNeoStd.Lattices.GPU.Trapdoor.Lifting

/-!
# The public row and the cached syndrome

The public row stays in evaluation order. A proposal uses either one
product or a low and a high product. In the latter case the two slot
values are combined by a 64-bit shift and add before the inverse NTT.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform

open Cslib Matrix SigabaNeo.Lattices.Trapdoor.MP12
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
noncomputable section

open Profile
variable {w b : ℕ}

/-- The transformed left block followed by `subtract_kernel` on the right block. -/
def publicSlots (b : ℕ) (a : Left 1024 136 2013265921) (t : Secret w) :
    Fin 136 ⊕ Fin w → Fin 1024 → ZMod 2013265921 :=
  Sum.elim (fun i ↦ mainTable.transform (a i)) fun j s ↦
    Table.sub (power 2013265921 (b % 2013265921) j.val)
      (Table.inner (fun i ↦ secretSlot t mainTable j i s)
        (fun i ↦ mainTable.transform (a i) s) 0)

theorem publicSlots_eq (b : ℕ) (hw : w ≤ 60) (a : Left 1024 136 2013265921) (t : Secret w) :
    publicSlots b a t =
      mainTable.transform ∘ publicRow a (rowGadget 1024 2013265921 b) (residues 2013265921 t) := by
  funext u s
  cases u with
  | inl i => rfl
  | inr j =>
    have hk : j.val < 2^32 := by omega
    have ha : b % 2013265921 < 2^32 := (Nat.mod_lt _ (by decide : 0 < 2013265921)).trans
      (by decide)
    simp only [publicSlots, publicRow, residues, secretSlot, Sum.elim_inr, Function.comp_apply,
      mainTable.sub_eq, mainTable.inner_eq (by decide : 136 ≤ 196), add_zero,
      power_cast (P := 2013265921) (by decide) (by decide) ha hk, ZMod.natCast_mod,
      rowGadget, nsmul_eq_mul, mul_one, mainTable.transform_at, map_sub, map_sum, map_mul,
      map_pow, map_natCast, Nat.cast_pow]
    apply congrArg (fun x : ZMod 2013265921 ↦ (b : ZMod 2013265921)^j.val - x)
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Reconstruct a coefficient-domain key from its two primary NTT buffers.
The second secret buffer and the Gram matrices are deterministic caches. -/
def readKey (b : ℕ) (a : Left 1024 136 2013265921) (t : Secret w) : Public w × Secret w :=
  (fun i ↦ mainTable.restore (publicSlots b a t i), fun j i ↦ .ofCoeffs fun r ↦
    Recovery.centered ((mainTable.restore (secretSlot t mainTable j i)).coeffs r).val)

theorem readKey_eq (b : ℕ) (hw : w ≤ 60) (a : Left 1024 136 2013265921)
    (x : Fin w → Code 1024 136 5) :
    readKey b a (SigabaNeo.Lattices.Trapdoor.MP12.decode 2 x) = trapGen 2 (rowGadget 1024 2013265921 b) a x := by
  simp only [readKey, publicSlots_eq b hw, Function.comp_apply, secretSlot,
    mainTable.restore_transform, trapGen, Prod.mk.injEq, true_and]
  funext j i
  ext r
  change Recovery.centered (↑(short 2 (x j i r)) : ZMod 2013265921).val = short 2 (x j i r)
  have he := Recovery.centered_eq ((short_bound 2 (x j i r)).trans (by decide))
  unfold Recovery.q at he
  rwa [← ZMod.val_intCast, Int.toNat_natCast] at he

def merge (b : ℕ) (x y : ZMod 2013265921) : ZMod 2013265921 :=
  ((x.val + y.val * 2^Decision.shift b) % 2^64 % 2013265921 : ℕ)

theorem merge_lt (b : ℕ) (x y : ZMod 2013265921) :
    x.val + y.val * 2^Decision.shift b < 2^64 := by
  have h := Nat.mul_le_mul y.val_lt.le (Nat.pow_le_pow_right (by decide : 0 < 2) (Decision.shift_le b))
  exact (Nat.add_le_add x.val_lt.le h).trans_lt (by decide)

theorem merge_eq (b : ℕ) (x y : ZMod 2013265921) :
    merge b x y = x + y * 2^Decision.shift b := by
  rw [merge, Nat.mod_eq_of_lt (merge_lt b x y), ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat]

def publicProduct (a : Public w) (v : Generated.Coordinates w) (s : Fin 1024) :=
  let u := readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) 2013265921 v
  Table.inner (fun i : Fin (136+w) ↦ mainTable.transform (a (finSumFinEquiv.symm i)) s)
    (fun i ↦ mainTable.transform (u (finSumFinEquiv.symm i)) s) 0

theorem publicProduct_eq (hw : w ≤ 60) (a : Public w) (v : Generated.Coordinates w)
    (s : Fin 1024) :
    publicProduct a v s = mainTable.atSlot s
      ((oneRow a *ᵥ readMod 2013265921 v) ()) := by
  simp only [publicProduct, mainTable.inner_eq (show 136+w ≤ 196 by omega), add_zero,
    mainTable.transform_at, oneRow, mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun i ↦ rfl

def ap (b : ℕ) (a : Public w) (v : Generated.Coordinates w) : Target :=
  let lo := publicProduct a (Lifting.storedLow b 2013265921 v)
  if Lifting.components b = 1 then mainTable.restore lo
  else mainTable.restore fun s ↦ merge b (lo s) (publicProduct a (Lifting.storedHigh b 2013265921 v) s)

section Syndrome
variable {v : Generated.Coordinates w} (hp : ∀ i, |v i| ≤ Lifting.proposal b)

private def inputs (v : Generated.Coordinates w) :=
  readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) 2013265921 v

include hp in
private theorem kept (hk : Lifting.components b = 1) :
    inputs (Lifting.storedLow b 2013265921 v) = inputs v := by
  funext j
  apply Negacyclic.coeffs_injective
  funext i
  let k := Fintype.equivFin _ (j,i)
  change (↑(Lifting.storedLow b 2013265921 v k) : ZMod 2013265921) = ↑(v k)
  simp only [Lifting.storedLow, hk, ↓reduceIte]
  rw [(Lifting.kept_residue hk (hp k) (by decide) (by decide)).1,
    ZMod.intCast_mod]

include hp in
private theorem splitInput (hk : Lifting.components b ≠ 1) :
    inputs v = inputs (Lifting.storedLow b 2013265921 v) +
      (2^Decision.shift b : ℕ) • inputs (Lifting.storedHigh b 2013265921 v) := by
  funext j
  apply Negacyclic.coeffs_injective
  funext i
  let k := Fintype.equivFin _ (j,i)
  rw [Pi.add_apply, Negacyclic.coeffs_add, Pi.add_apply, Pi.smul_apply,
    Negacyclic.coeffs_smul, Pi.smul_apply, nsmul_eq_mul]
  change (↑(v k) : ZMod 2013265921) = ↑(Lifting.storedLow b 2013265921 v k) +
    (↑(2^Decision.shift b : ℕ) : ZMod 2013265921) * ↑(Lifting.storedHigh b 2013265921 v k)
  simp only [Lifting.storedLow, hk, ↓reduceIte]
  rw [Lifting.storedHigh,
    (Lifting.high_residue (hp k) (by decide) (by decide)).1, ZMod.intCast_mod, mul_comm]
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun z : ℤ ↦ (z : ZMod 2013265921))
      (Lifting.split_eq b (v k)).symm

include hp in
theorem ap_eq (hw : w ≤ 60) (a : Public w) :
    ap b a v = (oneRow a *ᵥ readMod 2013265921 v) () := by
  unfold ap
  refine Eq.trans ?_ (mainTable.restore_transform _)
  change _ = mainTable.restore (mainTable.transform ((oneRow a *ᵥ inputs v) ()))
  split
  · rename_i hk
    apply congrArg mainTable.restore
    funext s
    rw [publicProduct_eq hw, mainTable.transform_at]
    exact congrArg (fun z ↦ mainTable.atSlot s ((oneRow a *ᵥ z) ())) (kept hp hk)
  · rename_i hk
    apply congrArg mainTable.restore
    funext s
    rw [splitInput hp hk, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
      mainTable.transform_at, map_add, map_mul, map_natCast, Nat.cast_pow, Nat.cast_ofNat,
      merge_eq, publicProduct_eq hw, publicProduct_eq hw, mul_comm]
    unfold inputs
    rfl

include hp in
theorem ap_syn (hw : w ≤ 60) (a : Public w) :
    coeffOrder (fun _ : Unit ↦ ap b a v) = syn (flatFin (oneRow a)) v := by
  rw [ringSyn, ap_eq hp hw]

end Syndrome

end
end SigabaNeo.Lattices.GPU.Trapdoor.Transform

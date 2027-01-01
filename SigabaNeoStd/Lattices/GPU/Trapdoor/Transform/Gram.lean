import SigabaNeoStd.Lattices.Trapdoor.MP12.Gram
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Products
import SigabaNeoStd.Lattices.GPU.Trapdoor.Recovery

/-!
# Preparation of the integral Gram matrix

The primary limb is formed directly in NTT order from reversed slots,
with an increment on the diagonal. Its inverse transform suffices both
to build the second limb and to check the absolute row sums.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform

open SigabaNeo.Lattices.RingMatrix (reduce)

open SigabaNeo.Lattices.NTT
open Cslib Matrix SigabaNeo.Lattices.Trapdoor.MP12
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile
noncomputable section

open scoped Matrix

variable {w : ℕ}
open Profile
variable (t : Secret w)

/-- Conditional wrap at the last canonical word of the diagonal slot. -/
def increment (x : ZMod 2013265921) : ZMod 2013265921 :=
  if x.val = 2013265920 then 0 else ↑(x.val + 1)

theorem increment_eq (x : ZMod 2013265921) : increment x = x + 1 := by
  unfold increment
  split
  · rename_i h
    rw [← ZMod.natCast_zmod_val x, h, ← Nat.cast_add_one]
    exact (ZMod.natCast_self _).symm
  · rw [Nat.cast_add_one, ZMod.natCast_zmod_val]

def secretSlot {p : ℕ} [Fact p.Prime] (tab : Table p) (j : Fin w) (i : Fin 136) :=
  tab.transform (reduce 1024 p (t j i))

def gramSlot (j k : Fin w) (s : Fin 1024) :=
  let d := Table.inner (fun i ↦ secretSlot t mainTable j i s.rev)
    (fun i ↦ secretSlot t mainTable k i s) 0
  if j = k then increment d else d

theorem gramSlot_eq (j k : Fin w) :
    gramSlot t j k = mainTable.transform (reduce 1024 2013265921 (gram t j k)) := by
  funext s
  simp only [gramSlot, secretSlot, mainTable.inner_eq (by decide : 136 ≤ 196), add_zero,
    mainTable.reversed, mainTable.transform_at, gram_entry, map_add, map_sum, map_mul,
    reduce_conjugate, increment_eq]
  split <;> simp

def primary (j k : Fin w) := mainTable.restore (gramSlot t j k)

theorem primary_eq (j k : Fin w) :
    primary t j k = reduce 1024 2013265921 (gram t j k) := by
  rw [primary, gramSlot_eq, mainTable.restore_transform]

def signed (j k : Fin w) : Negacyclic ℤ 1024 :=
  .ofCoeffs fun r ↦ Recovery.centered ((primary t j k).coeffs r).val

def auxiliary (j k : Fin w) :=
  auxTable.transform (.ofCoeffs fun r ↦
    (Recovery.residue ((signed t j k).coeffs r) Recovery.aux : ZMod 1811939329))

variable {t} (ht : ∀ j i l, |(t j i).coeffs l| ≤ (2 : ℤ))

include ht in
theorem signed_eq (j k : Fin w) : signed t j k = gram t j k := by
  ext r
  rw [signed, primary_eq, Negacyclic.coeffs_ofCoeffs]
  change Recovery.centered (↑((gram t j k).coeffs r) : ZMod 2013265921).val = _
  have h := coeff_bound t (η := 2) ht j k r
  have he := Recovery.centered_eq (x := (gram t j k).coeffs r) (h.trans (by decide))
  unfold Recovery.q at he
  rw [← ZMod.val_intCast, Int.toNat_natCast] at he
  exact he

include ht in
theorem auxiliary_eq (j k : Fin w) :
    auxiliary t j k = auxTable.transform (reduce 1024 1811939329 (gram t j k)) := by
  apply congrArg auxTable.transform
  ext r
  have he := (Recovery.residue_centered ((primary t j k).coeffs r).val_lt).1
  change (Recovery.residue ((signed t j k).coeffs r) _ : ℤ) =
    (signed t j k).coeffs r % Recovery.aux at he
  rw [signed_eq ht] at he
  change (↑(Recovery.residue ((signed t j k).coeffs r) Recovery.aux) : ZMod 1811939329) =
    ↑((gram t j k).coeffs r)
  rw [signed_eq ht, ← Int.cast_natCast, he]
  exact ZMod.intCast_mod _ _

/-- Word-level row sums before the atomic maximum. Each sum fits in
64 bits even before reducing across the block. -/
def normWord (t : Secret w) (j : Fin w) := ∑ k, ∑ r, ((signed t j k).coeffs r).natAbs

include ht in
theorem normWord_spec :
    (Finset.univ.sup (normWord t) = rowBound (flatFin (rowX t))) ∧
    Finset.univ.sup (normWord t) ≤ 1 + 136 * 1024 * 2^2 * (w * 1024) := by
  have he : Finset.univ.sup (normWord t) = gramNorm t := by
    unfold normWord gramNorm
    simp only [signed_eq ht]
  rw [he, norm_eq]
  exact ⟨rfl, rowBound_general t (η := 2) ht⟩

include ht in
theorem normWord_lt (hw : w ≤ 60) (j : Fin w) : normWord t j < 2^64 := by
  have h := (Finset.le_sup (f := normWord t) (Finset.mem_univ j)).trans (normWord_spec ht).2
  omega

end
end SigabaNeo.Lattices.GPU.Trapdoor.Transform

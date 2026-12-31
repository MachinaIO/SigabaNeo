import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Products
import SigabaNeoStd.Lattices.GPU.Trapdoor.Recovery

/-!
# Preparation of the integral Gram matrix

The primary limb is formed directly in NTT order from reversed slots,
with an increment on the diagonal. Its inverse transform suffices both
to build the second limb and to check the absolute row sums.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform

open Cslib Matrix SigabaNeo.Lattices.Trapdoor.MP12
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
noncomputable section

open scoped Matrix

variable {N w m p : ℕ}

@[simp] theorem conjugate_zero {R : Type*} [CommRing R] :
    conjugate (0 : Negacyclic R N) = 0 := by
  ext i
  simp [coeffs_conjugate]

@[simp] theorem conjugate_one {R : Type*} [CommRing R] :
    conjugate (1 : Negacyclic R N) = 1 := by
  ext i
  by_cases h : i.val = 0
  · simp [coeffs_conjugate, Negacyclic.coeffs_one, h]
  · have hf : (flip i).val ≠ 0 := by simp only [flip, h, ↓reduceIte]; omega
    simp [coeffs_conjugate, Negacyclic.coeffs_one, h, hf]

def adjoint (t : Trap N m w) := (rowX t)ᵀ.map conjugate

theorem adjoint_flat (t : Trap N m w) : flatFin (adjoint t) = (flatFin (rowX t))ᵀ := by
  rw [adjoint, flatFin, flatFin, flat_conjugate_transpose, transpose_submatrix]

theorem adjoint_mul (t : Trap N m w) (v : (Fin m ⊕ Fin w) → Negacyclic (ZMod p) N) (j : Fin w) :
    ((adjoint t).map (reduce N p) *ᵥ v) j =
    (∑ i, conjugate (reduce N p (t j i)) * v (.inl i)) + v (.inr j) := by
  simp only [adjoint, mulVec, dotProduct, Fintype.sum_sum_type, map_apply, transpose_apply,
    rowX, fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply, reduce_conjugate, Matrix.one_apply]
  simp [apply_ite (reduce N p), apply_ite conjugate, ite_mul]

def gram (t : Trap N m w) := adjoint t * rowX t

theorem gram_entry (t : Trap N m w) (j k : Fin w) :
    gram t j k = (∑ i, conjugate (t j i) * t k i) + if j = k then 1 else 0 := by
  simp only [gram, adjoint, Matrix.mul_apply, Fintype.sum_sum_type, map_apply, transpose_apply,
    rowX, fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply, Matrix.one_apply]
  simp [apply_ite conjugate, eq_comm]

theorem gram_flat (t : Trap N m w) :
    flatFin (gram t) = (flatFin (rowX t))ᵀ * flatFin (rowX t) := by
  rw [← adjoint_flat]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, flatFin_mul, flatFin_mul, flatFin_mul, asPolys_coeffOrder,
    Matrix.mulVec_mulVec]
  rfl

theorem coeff_bound (t : Trap N m w) {η : ℕ} (h : ∀ j i l, |(t j i).coeffs l| ≤ (η : ℤ))
    (j k : Fin w) (r : Fin N) :
    |(gram t j k).coeffs r| ≤ (m : ℤ)*N*η^2+1 := by
  rw [gram_entry, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_sum,
    Finset.sum_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hg (i) : |(conjugate (t j i) * t k i).coeffs r| ≤ (N : ℤ)*η^2 := by
      rw [Negacyclic.coeffs_mul, ← rotMatrix_mulVec, rotMatrix_conjugate, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin N, (η : ℤ)*η := Finset.sum_le_sum fun s _ ↦ by
          rw [abs_mul, transpose_apply]
          exact mul_le_mul (abs_rotMatrix_le (h j i) s r) (h k i s)
            (abs_nonneg _) (by positivity)
        _ = _ := by simp [pow_two]
    exact (Finset.sum_le_sum fun i _ ↦ hg i).trans_eq (by simp [mul_assoc])
  · split
    · rw [Negacyclic.coeffs_one]
      split <;> norm_num
    · simp

/-- Every rotation reads the same set of absolute values. -/
theorem row_abs [NeZero N] (x : Negacyclic ℤ N) (i : Fin N) :
    ∑ j, (rotMatrix x.coeffs i j).natAbs = ∑ j, (x.coeffs j).natAbs := by
  refine Eq.trans ?_ ((Equiv.subLeft i).sum_comp fun j ↦ (x.coeffs j).natAbs)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = (x.coeffs (i-j)).natAbs
  simp only [rotMatrix, Matrix.of_apply]
  split
  · congr 2
    apply Fin.ext
    rw [Fin.val_sub, show N - j.val + i.val = N + (i.val - j.val) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Int.natAbs_neg]
    congr 2
    apply Fin.ext
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    dsimp only
    omega

/-- The per-block absolute sums and the maximum taken by `norm_kernel`. -/
def gramNorm (t : Trap N m w) :=
  Finset.univ.sup fun j ↦ ∑ k, ∑ r, ((gram t j k).coeffs r).natAbs

theorem norm_eq [NeZero N] (t : Trap N m w) :
    gramNorm t = rowBound (flatFin (rowX t)) := by
  let e := Fintype.equivFin (Fin w × Fin N)
  let f := fun j ↦ ∑ k, ∑ r, ((gram t j k).coeffs r).natAbs
  have h (i) : ∑ r, (flatFin (gram t) i r).natAbs = f (e.symm i).1 := by
    unfold flatFin
    simp only [submatrix_apply]
    rw [Equiv.sum_comp e.symm (fun j ↦ (flat (gram t) (e.symm i) j).natAbs),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ row_abs (gram t (e.symm i).1 j) (e.symm i).2
  rw [rowBound, ← gram_flat]
  simp_rw [h]
  apply le_antisymm
  · refine Finset.sup_le fun j _ ↦ ?_
    have := Finset.le_sup (f := fun i ↦ f (e.symm i).1)
      (Finset.mem_univ (e (j,0)))
    rw [Equiv.symm_apply_apply] at this
    exact this
  · exact Finset.sup_le fun i _ ↦ Finset.le_sup (f := f) (Finset.mem_univ _)

section Device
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

end Device

end
end SigabaNeo.Lattices.GPU.Trapdoor.Transform

import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Adjoint
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Integer

/-!
# Gram matrix cache and row sums

Invert the primary transform once. The signed coefficients determine
both the auxiliary transform and the maximum absolute row sum. Each
candidate reuses the primary and auxiliary cache.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Fixed.Unsigned (blockAt)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {p w n : ℕ} {t : Secret w}

abbrev Cache (C : Context) (w : ℕ) := Tiles C (w*w)

def invertGram (v : Cache C w) : Cache C w :=
  bundle finProdFinEquiv fun i : Fin w × Fin w ↦
    inverseTile mainTable (select finProdFinEquiv v i)

def gramAux (v : Cache C w) : Cache C w :=
  bundle finProdFinEquiv fun i : Fin w × Fin w ↦ toAux (select finProdFinEquiv v i)

def SignedGram (r : C.Input) (v : Cache C w) (t : Secret w) :=
  ∀ i : Fin w × Fin w, (select finProdFinEquiv v i).bits r =
    coefficients (gramLimb 2013265921 t i)

theorem invertGram_eq {v : Cache C w}
    (hv : v.bits r = tiles mainTable finProdFinEquiv (gramLimb 2013265921 t)) :
    SignedGram r (invertGram v) t := by
  have hh : (invertGram v).bits r = arrayBits (w*w)
      (fun i ↦ coefficients (gramLimb 2013265921 t (finProdFinEquiv.symm i))) := by
    apply tabulate_eq
    intro i
    exact inverseTile_eq mainTable (selected mainTable _ hv (finProdFinEquiv.symm i))
  intro i
  rw [select, Word.bits_slice, hh]
  change blockAt (32*1024) (arrayBits _ _) (finProdFinEquiv i).val = _
  rw [arrayBits_at, Equiv.symm_apply_apply]

theorem SignedGram.transport {D : Context} {s : D.Input} {x : Cache D w} {v : Cache C w}
    (h : SignedGram r v t) (hx : x.bits s = v.bits r) : SignedGram s x t := by
  intro i
  rw [select, Word.bits_slice, hx, ← Word.bits_slice]
  exact h i

variable (ht : ∀ j i l, |(t j i).coeffs l| ≤ (2:ℤ))
include ht

theorem gram_small (i : Fin w × Fin w) (j : Fin 1024) :
    |(gram t i.1 i.2).coeffs j| ≤ (1006632960:ℤ) :=
  (coeff_bound t (η := 2) ht i.1 i.2 j).trans (by decide)

theorem gramAux_eq {v : Cache C w} (hv : SignedGram r v t) :
    (gramAux v).bits r = tiles auxTable finProdFinEquiv (gramLimb 1811939329 t) := by
  apply bundle_eq
  intro i
  exact toAux_eq (hv i) (gram_small ht i)

def absWord (a : U64 C) : U64 C :=
  a.share (.constant 0 0) fun x _ ↦ Word.choose (isSet x 63) ((Word.constant 64 0).sub x) x

omit ht in
theorem absWord_eq {a : U64 C} {x : ℤ} (ha : a.bits r = BitVec.ofInt 64 x)
    (hx : |x| < 2^63) : (absWord a).bits r = BitVec.ofInt 64 |x| := by
  unfold absWord
  apply Word.share_eq
  intro D s y _ hy _
  have hi : (y.bits s).toInt = x := (congrArg BitVec.toInt (hy.trans ha)).trans (signed64 hx)
  have hr := (y.bits s).isLt
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_getLsbD_last] at hi
  rw [Word.bits_choose, isSet_eq, BitVec.testBit_toNat]
  change (if (y.bits s).getLsbD (64-1) then _ else _) = _
  split at hi <;> rename_i h
  · rw [ite_eq_left h, Word.bits_sub, Word.bits_constant, BitVec.zero_sub, hy, ha,
      abs_of_nonpos (by omega), BitVec.ofInt_neg]
  · rw [ite_eq_right h, hy, ha, abs_of_nonneg (by omega)]

def gramSum (v : Cache C w) (j : Fin w) : U64 C :=
  total 64 w fun i ↦ total 64 1024 fun k ↦
    absWord (center 2013265921 (readDword (select finProdFinEquiv v (j,i)) k))

set_option maxRecDepth 3000 in
theorem gramSum_eq (hw : w ≤ 60) {v : Cache C w} (hv : SignedGram r v t) (j : Fin w) :
    ((gramSum v j).bits r).toNat = normWord t j := by
  have he : (gramSum v j).bits r = BitVec.ofInt 64 ((normWord t j : ℕ):ℤ) := by
    simp only [normWord, signed_eq ht, Nat.cast_sum, Int.natCast_natAbs]
    apply total_eq
    intro i
    apply total_eq
    intro k
    exact absWord_eq (centered_at (hv (j,i)) k (gram_small ht (j,i) k))
      ((gram_small ht (j,i) k).trans_lt (by decide))
  rw [he, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (normWord_lt ht hw j)]

def matrixBound (v : Cache C w) : U64 C := largest w (gramSum v)

theorem matrixBound_eq (hw : w ≤ 60) {v : Cache C w} (hv : SignedGram r v t) :
    ((matrixBound v).bits r).toNat = rowBound (flatFin (rowX t)) :=
  (largest_eq (gramSum_eq ht hw hv)).trans (normWord_spec ht).1

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

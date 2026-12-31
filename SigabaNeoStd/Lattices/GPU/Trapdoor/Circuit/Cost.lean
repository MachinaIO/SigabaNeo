import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Advance
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Interval

/-!
# Accumulating the exact cost and extracting its fixed-point word

The 352-bit register is observed only through a 256-bit slice. The
signed buffer lemma connects that slice to the quantity used by the
acceptance test, including at iteration zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

variable {p : Generated.Coordinates w} {k : ℕ}

set_option exponentiation.threshold 1024

noncomputable def accumulated (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (k : ℕ) :=
  let X := flatFin (rowX t)
  BitVec.ofInt 352 (Accumulator.exactSum X (Decision.shift b) (Xᵀ *ᵥ p) k)

noncomputable def iterationBits (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (k : ℕ) :=
  let X := flatFin (rowX t)
  vectorBits 264 (Planes.unpack (Planes.state X (Decision.shift b) (Xᵀ *ᵥ p) k))

variable {v : VectorReg C 80 w} {y : VectorReg C 264 w} {a : Word C 352}

theorem startSum_eq (h : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (hv : v.bits r = vectorBits 80 ((flatFin (rowX t))ᵀ *ᵥ p))
    (hy : y.bits r = iterationBits b t p 0) :
    (inner v y).bits r = accumulated b t p 0 := by
  have hm := Lifting.image_bound h hp
  rw [accumulated, Accumulator.exactSum, Finset.sum_range_one]
  exact inner_eq hv hy (image_fits hm)
    (Planes.fits_state (rowBound_le h) (Decision.shift_le b) hm 0).value

theorem addSum_eq (h : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (hv : v.bits r = vectorBits 80 ((flatFin (rowX t))ᵀ *ᵥ p))
    (hy : y.bits r = iterationBits b t p (k+1)) (ha : a.bits r = accumulated b t p k) :
    (a.add (inner v y)).bits r = accumulated b t p (k+1) := by
  have hm := Lifting.image_bound h hp
  rw [Word.bits_add, ha, inner_eq hv hy (image_fits hm)
    (Planes.fits_state (rowBound_le h) (Decision.shift_le b) hm (k+1)).value, accumulated, ← BitVec.ofInt_add]
  simp only [accumulated, Accumulator.exactSum]
  rw [Finset.sum_range_succ _ (k+1)]

def costWord (b : ℕ) (a : Word C 352) := a.slice (64+Decision.shift b) 256

noncomputable def leading (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) :=
  Decision.firstTerm (scaledImage (realM (flatFin (rowX t))) (Decision.shift b) (realV p))

noncomputable def costAt (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (k : ℕ) :=
  Decision.partialSum (scaledGram (realM (flatFin (rowX t))))
    (scaledImage (realM (flatFin (rowX t))) (Decision.shift b) (realV p)) k

theorem costWord_eq (h : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (ha : a.bits r = accumulated b t p k) (hk : k ≤ 224) (hz : 0 ≤ costAt b t p k) :
    ((costWord b a).bits r).toNat = Decision.word (costAt b t p k) := by
  have hc := Lifting.column_generated h
  have hv := Lifting.image_bound h hp
  have hr := rowBound_le h
  have hn := coordinates_le h
  have hs := Lifting.proposal_bound hp
  refine Eq.trans ?_ (Accumulator.read_eq hc hn hr hs hv hk hz)
  rw [costWord, slice_nat, ha, accumulated, BitVec.toNat_ofInt, Accumulator.read,
    Accumulator.readWord, Accumulator.buffer_eq hc hn hr hs hv]
  rfl

theorem cost_zero (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) :
    costAt b t p 0 = leading b t p := by
  rw [costAt, leading, Decision.partialSum, Decision.firstTerm,
    Finset.sum_range_one, floorIterates, sq_dot]

theorem firstWord_eq (h : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (ha : a.bits r = accumulated b t p 0) :
    ((costWord b a).bits r).toNat = Decision.word (leading b t p) := by
  have he := cost_zero b t p
  have hz : 0 ≤ leading b t p := div_nonneg (sq_nonneg' _) (by positivity)
  exact (costWord_eq h hp ha (by decide) (he.symm ▸ hz)).trans (congrArg _ he)

theorem leading_le {b : ℕ} (t : Secret w) (p : Generated.Coordinates w)
    (hl : Decision.word (leading b t p) < 64 * 2^224) : leading b t p ≤ 64 := by
  have hz : 0 ≤ leading b t p := div_nonneg (sq_nonneg' _) (by positivity)
  have hn := not_le.mpr hl
  rw [Decision.word, Nat.le_floor_iff (mul_nonneg hz (by positivity))] at hn
  push_cast at hn
  linarith

theorem costAt_nonneg (h : Generated b pub t) (hd : leading b t p ≤ 64) (hk : k ≤ 224) :
    0 ≤ costAt b t p k := by
  have hr := rowBound_le h
  have hc := scaledGram_contraction _ (rowBound_spec (flatFin (rowX t)))
    (Nat.cast_nonneg _) (by exact_mod_cast hr)
  exact Decision.partial_nonneg hc (coordinates_le h) hd
    (Decision.nonzero_firstTerm _ p (Decision.shift_le b)) hk

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

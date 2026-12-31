import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Signed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Division

/-!
# Signed division and distance from a rational center

A complemented negative numerator becomes a nonnegative dividend.
Complementing the quotient again implements floor division. The side
of the proposal determines the sign of the distance, so the entire
128-bit register is available for the absolute value.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)

variable {C : Context} {r : C.Input} {d n : ℕ} {x z : ℤ}

def timesLow (a b : Word C n) (hn : 0 < n) : Word C n :=
  (a.fullMul b hn).slice 0 n

theorem timesLow_eq (a b : Word C n) (hn : 0 < n) (r : C.Input) :
    (timesLow a b hn).bits r = a.bits r * b.bits r := by
  apply BitVec.eq_of_toNat_eq
  rw [timesLow, slice_nat, Word.bits_fullMul, pow_zero, Nat.div_one, BitVec.toNat_mul]

def complement (a : Word C n) : Word C n := ((Word.constant n 0).sub (.constant n 1)).sub a

theorem complement_eq {a : Word C n} (ha : a.bits r = BitVec.ofInt n x) :
    (complement a).bits r = BitVec.ofInt n (-1-x) := by
  rw [complement, Word.bits_sub, Word.bits_sub, ha, ofInt_sub, BitVec.ofInt_neg,
    Word.bits_constant, Word.bits_constant, BitVec.zero_sub]
  rfl

def nonnegative (a : Word C 128) : Flag C := a.lt (.constant 128 (2^127))

theorem nonnegative_eq {a : Word C 128} (ha : a.bits r = BitVec.ofInt 128 x)
    (hx : |x| < 2^127) : (nonnegative a).test r = decide (0 ≤ x) := by
  have hr : (a.bits r).toInt = x := by
    rw [abs_lt] at hx
    rw [ha, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  rw [BitVec.toInt_eq_toNat_cond] at hr
  rw [nonnegative, Word.test_lt, Word.bits_constant, BitVec.toNat_ofNat, decide_eq_decide]
  have := (a.bits r).isLt
  split at hr <;> omega

def floorDiv (d : ℕ) (a : Word C 128) : Word C 128 :=
  if d = 1 then a else
    let dividend := Word.choose (nonnegative a) a (complement a)
    (quotient d dividend).share a fun t v ↦ Word.choose (nonnegative v) t (complement t)

theorem floorDiv_eq {a : Word C 128} (hd : 0 < d) (ha : a.bits r = BitVec.ofInt 128 x)
    (hx : |x| < 2^127) : (floorDiv d a).bits r = BitVec.ofInt 128 (x / d) := by
  rw [floorDiv]
  split
  · subst d
    simpa using ha
  apply Word.share_eq
  intro D s t v ht hv
  have ht' := congrArg BitVec.toNat ht
  simp only [quotient_eq _ hd, Word.bits_choose, nonnegative_eq ha hx, decide_eq_true_eq, ha,
    complement_eq ha] at ht'
  simp only [Word.bits_choose, nonnegative_eq (hv.trans ha) hx, decide_eq_true_eq]
  have hh := abs_lt.mp hx
  cases x with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast] at ht' hh ⊢
    rw [ite_eq_left (by omega), BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at ht'
    rw [ite_eq_left (by omega), ← Int.natCast_ediv, BitVec.ofInt_natCast, ← ht',
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | negSucc m =>
    rw [ite_eq_right (by omega), show -1-Int.negSucc m = (m:ℤ) by omega,
      BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht'
    have hq : t.bits s = BitVec.ofInt 128 (↑(m/d)) := by
      rw [BitVec.ofInt_natCast, ← ht', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ite_eq_right (by omega), complement_eq hq, Int.negSucc_ediv m (by omega),
      Int.natCast_ediv]
    congr 1
    change -1 - ((m:ℤ)/d) = -((m:ℤ)/d + 1)
    omega

def separation (d : ℕ) (a v : Word C 128) (right : Flag C) : Word C 128 :=
  let y := if d = 1 then v else timesLow v (.constant 128 d) (by decide)
  Word.choose right (y.sub a) (a.sub y)

theorem separation_eq {a v : Word C 128} {right : Flag C}
    (hd : 0 < d) (ha : a.bits r = BitVec.ofInt 128 x) (hv : v.bits r = BitVec.ofInt 128 z)
    (hr : right.test r = decide (x / d < z)) (hu : (z*d - x).natAbs < 2^128) :
    ((separation d a v right).bits r).toNat = (z*d - x).natAbs := by
  have hy : (if d = 1 then v else timesLow v (.constant 128 d) (by decide)).bits r =
      BitVec.ofInt 128 (z*d) := by
    split
    · subst d
      simpa using hv
    · rw [timesLow_eq, hv, Word.bits_constant, BitVec.ofInt_mul, BitVec.ofInt_natCast]
  have he : (separation d a v right).bits r = BitVec.ofInt 128 (↑(z*d-x).natAbs) := by
    simp only [separation, Word.bits_choose, hr, decide_eq_true_eq,
      Int.ediv_lt_iff_lt_mul (show (0:ℤ) < d by omega),
      Int.natCast_natAbs]
    split
    · rw [Word.bits_sub, hy, ha, abs_of_nonneg (by omega), ofInt_sub]
    · rw [Word.bits_sub, hy, ha, abs_of_nonpos (by omega), neg_sub, ofInt_sub]
  rw [he, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

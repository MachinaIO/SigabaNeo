import PE.ExpLUT.Practical.CircuitUniformCalibratedInstances

/-! Exact Q64 conversion from signed binary numerators and positive binary denominators. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.RationalTape
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables Binary
open Calibrated (Request Setting realPins scalePins choiceCount matrix spread)
open PreimageSampling FixedPoint
open Param (bits Rotation)
variable {A : Type} {E : A ↪ List Bool}

abbrev Ratio := ℤ × ℕ
abbrev encRatio := encPair encIntBin encNat
def pair (x : ℚ) : Ratio := (x.num,x.den)
def q64 (x : Ratio) := (x.1 * 2^64).tdiv (x.2 : ℤ)
def square (x : Ratio) := FixedPoint.mul 64 (q64 x) (q64 x)

theorem q64_eq (x : ℚ) : q64 (pair x) = raw x := by
  have e : x * 2^64 = (↑(x.num * 2^64 : ℤ) : ℚ) / ↑x.den := by
    push_cast
    rw [mul_div_right_comm,Rat.num_div_den]
    norm_num
  by_cases h : 0 ≤ x
  · have u : 0 ≤ x.num * 2^64 := mul_nonneg (Rat.num_nonneg.mpr h) (by positivity)
    rw [raw,ite_eq_left (mul_nonneg h (by positivity)),e,Rat.floor_intCast_div_natCast]
    exact Int.tdiv_eq_ediv_of_nonneg u
  · have u : 0 ≤ -(x.num * 2^64) := neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge (mt Rat.num_nonneg.mp h)) (by positivity))
    have v := mul_neg_of_neg_of_pos (lt_of_not_ge h) (show (0 : ℚ) < 2^64 by positivity)
    rw [raw,ite_eq_right (not_le.mpr v),e,←neg_div,←Int.cast_neg,Rat.floor_intCast_div_natCast,
      ←Int.tdiv_eq_ediv_of_nonneg u,Int.neg_tdiv,neg_neg]
    rfl

theorem square_eq (x : ℚ) : square (pair x) = squareQ x := by
  rw [square,q64_eq]; rfl

theorem sigma_eq (x : ℚ) : (q64 (pair x)).toNat = sigma x := by
  rw [q64_eq,raw,sigma]
  have e : (BlockSampler.IntegerTable.unit : ℚ) = 2^64 := by
    unfold BlockSampler.IntegerTable.unit
    push_cast
    rfl
  rw [e]
  split
  · rfl
  next h =>
    have l := le_of_not_ge h
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr (Int.floor_nonneg.mpr (neg_nonneg.mpr l))),
      Int.toNat_of_nonpos (Int.floor_nonpos l)]

variable {x : A → Ratio}
theorem q64_pt (a : ComputableTidilyInPolyTime x E encRatio) :
    ComputableTidilyInPolyTime (fun t => q64 (x t)) E encIntBin :=
  (trunc_pt (ComputableInPolyTime.intBin_mul' ((fst _ _).comp a).computableInPolyTime
    (ComputableInPolyTime.const _))
    (ComputableInPolyTime.intBin_natCast.comp ((snd _ _).comp a).computableInPolyTime)).tidy

theorem square_pt (a : ComputableTidilyInPolyTime x E encRatio) :
    ComputableTidilyInPolyTime (fun t => square (x t)) E encIntBin :=
  (mul_pt (q64_pt a).computableInPolyTime (q64_pt a).computableInPolyTime).tidy

theorem sigma_pt (a : ComputableTidilyInPolyTime x E encRatio) :
    ComputableTidilyInPolyTime (fun t => (q64 (x t)).toNat) E encNat :=
  (ComputableInPolyTime.intBin_toNat.comp (q64_pt a).computableInPolyTime).tidy

end ExpLUTSaved.Uniform.RationalTape

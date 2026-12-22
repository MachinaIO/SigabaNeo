import PE.ExpLUT.Practical.CircuitUniformKeyLDL

/-! Division and multiplication truncate toward zero. Multiplying a
rounded column by its pivot never needs more bits than the original
entry, even when the pivot vanishes or is negative. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Precision
open FixedPoint ExpLUTSaved.KeyNet
open ExpLUTSaved.Net ExpLUTSaved.RingNet ExpLUTSaved.EncNet
open SpectralSampler PreimageSampling FinitePE BlockSampler
open scoped ComplexConjugate
variable {n m k h b s : ℕ} {p : Params} {P : Profile p} {f : BlockSampler.Factors}

private theorem trunc_size (x : ℝ) :
    ((trunc x).natAbs : ℝ) = (⌊|x|⌋ : ℤ) := by
  unfold trunc
  simp only [show ∀ a : ℤ, (a.natAbs : ℝ) = |(a : ℝ)| from fun a => by simp]
  split
  next a => rw [abs_of_nonneg a,abs_of_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr a))]
  next a =>
    rw [abs_of_neg (lt_of_not_ge a),Int.cast_neg,abs_neg,
      abs_of_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (by linarith)))]

theorem raw_bound (x : ℝ) : ((ExpLUTSaved.KeyNet.raw x).natAbs : ℝ) ≤ |x| *2^64 := by
  rw [ExpLUTSaved.KeyNet.raw,trunc_size,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^64)]
  exact Int.floor_le _

theorem quant_le (x : ℝ) : |quantize 64 x| ≤ |x| := by
  change |((ExpLUTSaved.KeyNet.raw x : ℝ) / 2^64)| ≤ _
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^64),div_le_iff₀ (by positivity)]
  simpa using raw_bound x

theorem raw_mono {x y : ℝ} (e : |x| ≤ |y|) : (ExpLUTSaved.KeyNet.raw x).natAbs.size ≤ (ExpLUTSaved.KeyNet.raw y).natAbs.size := by
  apply Nat.size_le_size
  suffices (((ExpLUTSaved.KeyNet.raw x).natAbs : ℝ) ≤ (ExpLUTSaved.KeyNet.raw y).natAbs) by exact_mod_cast this
  simp only [ExpLUTSaved.KeyNet.raw,trunc_size,abs_mul]
  exact Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_right e (abs_nonneg _)))

theorem scaled (x d : ℝ) :
    (ExpLUTSaved.KeyNet.raw (quantize 64 (quantize 64 (x/d) * d))).natAbs.size ≤ (ExpLUTSaved.KeyNet.raw x).natAbs.size := by
  apply raw_mono
  apply (quant_le _).trans
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (quant_le _) (abs_nonneg _)).trans
  rw [←abs_mul]
  by_cases e : d = 0
  · simp [e]
  · rw [div_mul_cancel₀ _ e]

theorem col (A : LDL.Mat (n+1)) (i : Fin n) :
    height (LDL.roundC 64 (LDL.column 64 A i.succ * (LDL.pivot A : ℂ))) ≤
      height (A i.succ 0) := by
  simp only [height,LDL.column,Fin.cons_succ,LDL.roundC,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,Complex.div_ofReal_re,
    Complex.div_ofReal_im]
  exact max_le_max (scaled _ _) (scaled _ _)

theorem height_norm {x : ℂ} (e : ‖x‖ ≤ (2:ℝ)^h) : height x ≤ h+65 := by
  have a (r : ℝ) (u : |r| ≤ ‖x‖) : (ExpLUTSaved.KeyNet.raw r).natAbs.size ≤ h+65 := by
    apply Nat.size_le.mpr
    have t := (raw_bound r).trans (mul_le_mul_of_nonneg_right (u.trans e) (by positivity : (0:ℝ) ≤ 2^64))
    rw [← pow_add] at t
    have : (ExpLUTSaved.KeyNet.raw r).natAbs ≤ 2^(h+64) := by exact_mod_cast t
    exact this.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  exact max_le (a _ (Complex.abs_re_le_norm _)) (a _ (Complex.abs_im_le_norm _))

end Precision
end ExpLUTSaved.Uniform

import PE.ExpLUT.Practical.Marginal.Iso
import PE.ExpLUT.Practical.Marginal.Wrap

namespace AdvancedEncryption.ExpLUT.Practical.Source.Marginal
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {ι : Type} [Fintype ι] {p : Params}

variable [DecidableEq ι] {i j : ι} {s : ℚ}

/-- The broad test has expectation near one on good seeds. Its deficit
controls wraps of the unbounded integer rounding outputs. -/
theorem broad_lower (hij : i ≠ j) (hs : 0 < s)
    (hu : 16 ≤ variance s) (hu' : variance s ≤ 25) (c : ι → ℝ)
    (hc : |c i + c j| ≤ 10^20) (hn : Fintype.card ι ≤ 2^24) :
    ENNReal.ofReal (1-1/10^24) ≤
      avg (rounding hs c) (fun x => probe (10^80) ((x i+x j : ℤ):ℝ)) := by
  let T := 10^80 + 2*variance s
  have ht : 0 < T := by unfold T;linarith
  have he : 1-1/10^27 ≤ ratio (10^80) T :=
    ratio_lower (by norm_num) ht (by unfold T;linarith only [hu'])
  have hf : 1-1/10^27 ≤ bell T (c i+c j) := by
    have h : (c i+c j)^2/T ≤ 2/10^27 := by
      rw [div_le_iff₀ ht]
      have hx := pow_le_pow_left₀ (abs_nonneg _) hc 2
      rw [sq_abs] at hx
      unfold T
      linarith
    exact le_trans (by linarith only [h]) (Real.add_one_le_exp _)
  rw [ENNReal.ofReal_le_iff_le_toReal (probe_finite _ (by norm_num) _)]
  have hm := mul_le_mul he hf (by norm_num) (ratio_pos (by norm_num) ht).le
  have ha := hm.trans (two_round hij hs hu c (D := 10^80) (by norm_num) hn).1
  unfold slack at ha
  linarith only [ha]

def roundErr : ℝ := 521/10^17

theorem rounded_upper {q : ℕ} [NeZero q] (hq : 10^90 ≤ q) (hij : i ≠ j)
    (hs : 0 < s) (hu : 16 ≤ variance s) (hu' : variance s ≤ 25)
    (c : ι → ℝ) (hc : |c i + c j| ≤ 10^20) (hn : Fintype.card ι ≤ 2^24)
    {B D y : ℝ} (hb : 0 < B) (hd : 256 ≤ D) (hd' : 2*B^2 ≤ D)
    (he : |c i+c j-y| ≤ 52/10^16*B) :
    avg (rounding hs c) (fun x =>
      probe D (((x i + x j : ℤ) : ZMod q).valMinAbs:ℝ)) ≤
      probe (D+2*variance s) y + ENNReal.ofReal roundErr := by
  have hD : 0 < D := by linarith
  let T := D+2*variance s
  have hT : 0 < T := by unfold T;linarith
  have hr : ratio D T ≤ 1 := ratio_upper hD hT (by norm_num) (by unfold T;linarith)
  have hnarrow := (two_round hij hs hu c hd hn).2
  have hl : ratio D T * bell T (c i+c j) ≤ bell T y + 52/10^16 := by
    exact (mul_le_of_le_one_left (bell_pos T _).le hr).trans
      (bell_shift hb (by unfold T;linarith) he)
  have hm : avg (rounding hs c) (fun x => probe D ((x i + x j : ℤ):ℝ)) ≤
      ENNReal.ofReal (bell T y + 52/10^16 + 1/10^26) := by
    rw [← ENNReal.ofReal_toReal (probe_finite _ hD _)]
    refine ENNReal.ofReal_le_ofReal (hnarrow.trans ?_)
    change slack * (ratio D T * bell T (c i+c j)) ≤ _
    unfold slack
    linarith only [hl, bell_le hT y]
  have hw := broad_lower hij hs hu hu' c hc hn
  have hh := avg_mono (rounding hs c) (fun x => cast_upper hq (x i+x j) hD)
  rw [avg_add, avg_scale, avg_add, avg_const] at hh
  let a := ENNReal.ofReal 2 * ENNReal.ofReal (1-1/10^24)
  apply (ENNReal.add_le_add_iff_left (a := a) (by unfold a;finiteness)).mp
  rw [add_comm a]
  refine (add_le_add le_rfl (mul_le_mul_right hw _)).trans
    (hh.trans ((add_le_add hm le_rfl).trans ?_))
  change _ ≤ a + (ENNReal.ofReal (bell T y) + ENNReal.ofReal roundErr)
  have hpos := bell_pos T y
  unfold a roundErr
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by norm_num),
    ← ENNReal.ofReal_add (bell_pos _ _).le (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end
end AdvancedEncryption.ExpLUT.Practical.Source.Marginal

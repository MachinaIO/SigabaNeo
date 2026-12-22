import PE.ExpLUT.Practical.Assumptions
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational enclosures for the statistical trapdoor sampler's key cutoffs.
All square-root endpoints are checked by squaring. The logarithm arguments
are powers of two, so one enclosure for log 2 suffices. -/

namespace AdvancedEncryption.ExpLUT.Practical

noncomputable section
open Real

private def variance (t b x y z u : ℝ) :=
  ((b + 1) * t) ^ 2 * (1 + (t * x * (y + z + u)) ^ 2) + t ^ 2

private theorem variance_mono {t b x y z u X Y Z U : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u)
    (xx : x ≤ X) (yy : y ≤ Y) (zz : z ≤ Z) (uu : u ≤ U) :
    variance t b x y z u ≤ variance t b X Y Z U := by
  unfold variance
  have hx' := hx.trans xx
  have hy' := hy.trans yy
  have hz' := hz.trans zz
  have hu' := hu.trans uu
  gcongr

private theorem cutoff {t b n m d k : ℝ} (e : ℕ) (x X y Y z Z u U : ℝ)
    (ht : 0 ≤ t) (hk : 0 ≤ k) (he : 512 * n = 2 ^ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hU : 0 ≤ U)
    (xn : x ^ 2 ≤ n) (nx : n ≤ X ^ 2)
    (ym : y ^ 2 ≤ m) (my : m ≤ Y ^ 2)
    (zd : z ^ 2 ≤ d) (dz : d ≤ Z ^ 2)
    (ul : u ^ 2 ≤ e * (0.6931471803 : ℝ)) (lu : e * (0.6931471808 : ℝ) ≤ U ^ 2)
    (lo : (k * 2 / 13) ^ 2 ≤ variance t b x y z u)
    (hi : variance t b X Y Z U < ((k + 1) * 2 / 13) ^ 2) :
    let w := 13 * √(variance t b (√n) (√m) (√d) (√(log (512 * n)))) / 2
    k ≤ w ∧ w < k + 1 := by
  have loglo : u ^ 2 ≤ log (512 * n) := by
    rw [he, Real.log_pow]
    exact ul.trans (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity))
  have loghi : log (512 * n) ≤ U ^ 2 := by
    rw [he, Real.log_pow]
    exact (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity)).trans lu
  constructor
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm (13:ℝ),
      ← div_le_iff₀ (by norm_num : (0:ℝ) < 13)]
    exact Real.le_sqrt_of_sq_le (lo.trans (variance_mono ht hx hy hz hu
      (Real.le_sqrt_of_sq_le xn) (Real.le_sqrt_of_sq_le ym)
      (Real.le_sqrt_of_sq_le zd) (Real.le_sqrt_of_sq_le loglo)))
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm (13:ℝ),
      ← lt_div_iff₀ (by norm_num : (0:ℝ) < 13), Real.sqrt_lt' (by positivity)]
    exact lt_of_le_of_lt (variance_mono ht (sqrt_nonneg _) (sqrt_nonneg _)
      (sqrt_nonneg _) (sqrt_nonneg _) (sqrt_le_iff.mpr ⟨hX, nx⟩)
      (sqrt_le_iff.mpr ⟨hY, my⟩) (sqrt_le_iff.mpr ⟨hZ, dz⟩)
      (sqrt_le_iff.mpr ⟨hU, loghi⟩)) hi

set_option maxHeartbeats 1000000 in
theorem smallNoisy_width : TrapdoorWidthOK smallNoisy := by
  apply cutoff (t := (trapdoorStdDev : ℝ)) (b := 1024) (n := 16)
    (m := 126) (d := 21) (k := 10505694) 13
    4 4 11.2249721603 11.2249721604 4.5825756949 4.5825756950
    3.0018183395 3.0018183407 <;> norm_num [variance, trapdoorStdDev]

theorem small_width : TrapdoorWidthOK small := smallNoisy_width

set_option maxHeartbeats 1000000 in
theorem calendar_width : TrapdoorWidthOK calendar := by
  apply cutoff (t := (trapdoorStdDev : ℝ)) (b := 4096) (n := 32768)
    (m := 265) (d := 30) (k := 2610114297) 24
    181.01933598375 181.01933598376 16.27882059609 16.27882059610
    5.47722557505 5.47722557506 4.07866795991 4.07866796139 <;>
    norm_num [variance, trapdoorStdDev]

end
end AdvancedEncryption.ExpLUT.Practical

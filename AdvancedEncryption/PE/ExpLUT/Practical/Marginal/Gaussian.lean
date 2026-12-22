import PE.ExpLUT.Practical.Marginal.Test
import PE.ExpLUT.Practical.Marginal.Square

namespace AdvancedEncryption.ExpLUT.Practical.Source.Marginal
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {ι : Type} [Fintype ι] {p : Params}

def slack : ℝ := 1 + 1/10^28
def ratio (D T : ℝ) := spanG D / spanG T

theorem ratio_pos {D T : ℝ} (hd : 0 < D) (ht : 0 < T) : 0 < ratio D T :=
  div_pos (span_pos hd) (span_pos ht)

theorem ratio_sq {D T : ℝ} (hd : 0 < D) (ht : 0 < T) : ratio D T ^ 2 * T = D := by
  unfold ratio spanG
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have := Real.pi_pos
  field_simp

theorem probe_even (D x : ℝ) : probe D (-x) = probe D x := by simp [probe,bell]

def BandSum (U : ℤ → ℝ≥0∞) (D : ℝ) := (∑' y, U y) ∈ Set.Icc
  (ENNReal.ofReal (spanG D*(1-1/2^160))) (ENNReal.ofReal (spanG D*(1+1/2^160)))

theorem band_avg {α : Type} (μ : PMF α) (f : α → ℝ) {D : ℝ} (hd : 16 ≤ D) :
    BandSum (fun y => avg μ (fun x => probe D (y-f x))) D := by
  unfold BandSum avg
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  constructor
  · exact (avg_const μ _).symm.le.trans (avg_mono μ fun x => (scalar_band hd (f x)).1)
  · exact (avg_mono μ (fun x => (scalar_band hd (f x)).2)).trans_eq (avg_const μ _)

/-- Sum over integer translates of the scalar test. The common multivariate
normalizer cancels between the two cross products. -/
theorem compare_sums {U R : ℤ → ℝ≥0∞} {D T b : ℝ} (hd : 16 ≤ D) (ht : 16 ≤ T)
    (hu : BandSum U D) (he : ∀ y : ℤ, U y = probe T (y-b) * R y)
    (hr : ∀ y z, R y ≤ K * R z) :
    ratio D T * bell T b ≤ slack * (U 0).toReal ∧
    (U 0).toReal ≤ slack * (ratio D T * bell T b) := by
  have hp : 0 < D := by linarith
  have hq : 0 < T := by linarith
  have hD := span_pos hp
  have hT := span_pos hq
  let F (y : ℤ) := probe T (y-b)
  have hk : F 0 = probe T b := by simp [F,probe_even]
  have hl : BandSum F T := scalar_band ht b
  have hc (y z : ℤ) : U y * F z ≤ K * U z * F y := by
    rw [he,he]
    change F y * R y * F z ≤ K * (F z * R z) * F y
    exact (mul_le_mul_left (mul_le_mul_right (hr y z) _) _).trans_eq (by ac_rfl)
  have h₁ : ENNReal.ofReal (spanG D*(1-1/2^160)) * probe T b ≤
      K * U 0 * ENNReal.ofReal (spanG T*(1+1/2^160)) := by
    rw [← hk]
    refine (mul_le_mul_left hu.1 _).trans (le_trans ?_ (mul_le_mul_right hl.2 _))
    rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun y => hc y 0
  have h₂ : U 0 * ENNReal.ofReal (spanG T*(1-1/2^160)) ≤
      K * ENNReal.ofReal (spanG D*(1+1/2^160)) * probe T b := by
    rw [← hk]
    refine (mul_le_mul_right hl.1 _).trans (le_trans ?_ (mul_le_mul_left (mul_le_mul_right hu.2 _) _))
    rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun y => hc 0 y
  have hu0 : U 0 ≠ ∞ := ne_of_lt (((le_tsum U 0).trans hu.2).trans_lt ENNReal.ofReal_lt_top)
  have hm : (0:ℝ) ≤ 1-1/2^160 := by norm_num
  have hb := bell_pos T b
  unfold K probe at h₁ h₂
  rw [← ENNReal.ofReal_toReal hu0,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁ h₂
  unfold ratio slack
  rw [div_mul_eq_mul_div,div_le_iff₀ hT,← mul_div_assoc, le_div_iff₀ hT]
  constructor
  · linarith only [h₁, mul_nonneg ENNReal.toReal_nonneg hT.le (a := (U 0).toReal)]
  · linarith only [h₂,mul_pos hD hb]

/-- Smoothed one-dimensional projection estimate on the original discrete law.
The response vector w solves the precision system. -/
theorem gaussian [DecidableEq ι] {μ : PMF (ι → ℤ)} {A : Matrix ι ι ℝ}
    {v w a : ι → ℝ} {C : ℝ≥0∞} {D T : ℝ} (hp : A.PosDef)
    (hl : ∀ x, μ x = kernel (quad A (realVec x-a)) * C)
    (hw : A *ᵥ w = v) (ht : T = D + v ⬝ᵥ w) (hd : 16 ≤ D)
    (hn : Fintype.card ι ≤ 2^24) (hwide : Wide (update A v D)) :
    let E := (avg μ (fun x => probe D (v ⬝ᵥ realVec x))).toReal
    ratio D T * bell T (v ⬝ᵥ a) ≤ slack * E ∧ E ≤ slack * (ratio D T * bell T (v ⬝ᵥ a)) := by
  subst T
  have hd' : 0 < D := by linarith
  have hT : 16 ≤ D + v ⬝ᵥ w := hd.trans (le_add_of_nonneg_right (by
    rw [dotProduct_comm,← hw]; exact nonneg_quad hp w))
  let c (y : ℤ) := a + ((y - v ⬝ᵥ a)/(D + v ⬝ᵥ w)) • w
  let R (y : ℤ) := theta (update A v D) (c y) * C
  have hr (y z : ℤ) : R y ≤ K * R z :=
    (mul_le_mul_left (shifted_ratio hwide hn (c y) (c z)) C).trans_eq (mul_assoc _ _ _)
  have he (y : ℤ) : avg μ (fun x => probe D (y-v ⬝ᵥ realVec x)) =
      probe (D+v ⬝ᵥ w) (y-v ⬝ᵥ a) * R y := by
    unfold avg R theta
    rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    dsimp only
    rw [hl, mul_right_comm, ← mul_assoc]
    congr 1
    change kernel _ * kernel _ = kernel _ * kernel _
    rw [← kernel_add,← kernel_add, rank_square hp hw hd']
  have h := compare_sums hd hT (band_avg μ (fun x => v ⬝ᵥ realVec x) hd) he hr
  simpa only [Int.cast_zero,zero_sub,probe_even] using h

end
end AdvancedEncryption.ExpLUT.Practical.Source.Marginal

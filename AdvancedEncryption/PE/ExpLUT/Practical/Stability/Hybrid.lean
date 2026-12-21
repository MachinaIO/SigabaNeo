import PE.ExpLUT.Practical.Stability.Linear

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Remove the seed-dependent rounding normalizers, then the output-dependent
seed normalizer. No continuous approximation or seed truncation is used. -/
variable [DecidableEq ι] [DecidableEq κ]
variable {s t : ℚ} (hs : 0 < s) (ht : 0 < t) (C : Matrix ι κ ℝ)

def linearLaw := (sphereLaw κ hs).bind fun z => rounding ht (C *ᵥ realVec z)

def raw (s t : ℚ) (C : Matrix ι κ ℝ) (x : ι → ℤ) :=
  normFactor κ s * weight (shape C (variance t) (variance s)) x *
    theta (precision C (variance t) (variance s)) (offset C (variance t) (variance s) (realVec x))

include ht in
theorem raw_eq (x : ι → ℤ) :
    raw s t C x = ∑' z, sphereLaw κ hs z *
      kernel (quad (iso ι t) (realVec x - C *ᵥ realVec z)) := by
  rw [raw, theta, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [sphereLaw_apply, spherical, iso_quad, mul_comm _ (normFactor κ s), mul_assoc (normFactor κ s), mul_assoc (normFactor κ s),
    ← kernel_add, complete (variance_pos ht) (variance_pos hs), kernel_add, weight]

theorem sandwich (hw : 16 ≤ variance t) (hn : Fintype.card ι ≤ 2^24) (x : ι → ℤ) :
    let m := theta (iso ι t) 0
    linearLaw hs ht C x * m ≤ K * raw s t C x ∧
    raw s t C x ≤ K * (linearLaw hs ht C x * m) := by
  dsimp only
  rw [linearLaw, PMF.bind_apply, raw_eq hs ht, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  constructor <;> refine tsum_le_tsum fun z => ?_
  all_goals
    let c := C *ᵥ realVec z
    have e : kernel (quad (iso ι t) (realVec x - c)) = rounding ht c x * theta (iso ι t) c := by
      rw [rounding_apply ht hw, mul_assoc, ENNReal.inv_mul_cancel
        (theta_pos _ _).ne' (iso_finite ht hw _), mul_one]
    unfold c at e
    rw [e, ← mul_assoc]
  · rw [mul_assoc K, ← mul_assoc (sphereLaw κ hs z), mul_left_comm K]
    exact mul_le_mul_right (shifted_ratio (iso_wide ht hw) hn _ _) _
  · rw [mul_left_comm K]
    exact mul_le_mul_right (shifted_ratio (iso_wide ht hw) hn _ _) _

theorem cross (hw : 16 ≤ variance t) (hn : Fintype.card ι ≤ 2^24)
    (hz : Wide (precision C (variance t) (variance s))) (hm : Fintype.card κ ≤ 2^24)
    (x y : ι → ℤ) :
    let w := weight (shape C (variance t) (variance s))
    linearLaw hs ht C x * w y ≤ K^3 * (linearLaw hs ht C y * w x) := by
  let w := weight (shape C (variance t) (variance s))
  let m := theta (iso ι t) 0
  have hraw : raw s t C x * w y ≤ K * (raw s t C y * w x) := by
    unfold raw
    refine (mul_le_mul_left (mul_le_mul_right (shifted_ratio hz hm
      (offset C (variance t) (variance s) (realVec x))
      (offset C (variance t) (variance s) (realVec y))) _) _).trans_eq ?_
    unfold K w
    ac_rfl
  apply (ENNReal.mul_le_mul_iff_left (theta_pos (iso ι t) 0).ne' (iso_finite (ι := ι) ht hw 0)).mp
  calc
    _ = linearLaw hs ht C x * m * w y := by ac_rfl
    _ ≤ K * raw s t C x * w y := mul_le_mul_left (sandwich hs ht C hw hn x).1 _
    _ = K * (raw s t C x * w y) := by ac_rfl
    _ ≤ K * (K * (raw s t C y * w x)) := mul_le_mul_right hraw _
    _ ≤ K * (K * (K * (linearLaw hs ht C y * m) * w x)) :=
      mul_le_mul_right (mul_le_mul_right (mul_le_mul_left (sandwich hs ht C hw hn y).2 _) _) _
    _ = _ := by rw [pow_succ, sq]; unfold m w; ac_rfl

theorem linear_tv (hw : 16 ≤ variance t) (hn : Fintype.card ι ≤ 2^24)
    (hz : Wide (precision C (variance t) (variance s))) (hm : Fintype.card κ ≤ 2^24)
    (hf : (∑' x, weight (shape C (variance t) (variance s)) x) ≠ ∞) :
    CloseTo (linearLaw hs ht C) (PMF.normalize _ (weight_pos _) hf) (ENNReal.ofReal (1/2^100)) := by
  let q := PMF.normalize _ (weight_pos _) hf
  have h (x y : ι → ℤ) : linearLaw hs ht C x * q y ≤ K^3 * (linearLaw hs ht C y * q x) := by
    unfold q
    rw [PMF.normalize_apply, PMF.normalize_apply, ← mul_assoc, ← mul_assoc (linearLaw hs ht C y),
      ← mul_assoc]
    exact mul_le_mul_left (cross hs ht C hw hn hz hm x y) _
  apply CloseTo.symm
  apply CloseTo.of_le_apply (by norm_num)
  intro x
  have hk : ENNReal.ofReal (1-1/2^100) * K^3 ≤ 1 := by
    rw [K, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (mul_le_mul_right (normalize_ratio h x) _).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_left hk _).trans_eq (one_mul _)

end
end AdvancedEncryption.ExpLUT.Practical.Stability

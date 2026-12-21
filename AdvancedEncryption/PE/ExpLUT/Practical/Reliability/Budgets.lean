import PE.ExpLUT.Practical.Reliability.Rates

/-! Concrete failure estimates for Setup and Enc. The integer counts and
both inequalities on the noisy profile are checked by Lean. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

set_option exponentiation.threshold 9000 in
theorem reserve_caps :
    ((2^38:ℕ) : ℝ≥0∞) * (((2^31:ℕ) : ℝ≥0∞) / (2^64:ℕ))^128 ≤ ENNReal.ofReal (1/2^4186) ∧
    ((32768:ℕ) : ℝ≥0∞) * (((1:ℕ) : ℝ≥0∞) / (2^64:ℕ))^128 ≤ ENNReal.ofReal (1/2^8177) := by
  constructor <;>
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] <;>
    exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem setup_cap (H : Fits p) (ht : p.sigmaT = trapdoorStdDev)
    (hN : publicSlots p ≤ 2^38) : setupLaw p none ≤ ENNReal.ofReal (1/2^4186) :=
  (setup_bound H ht).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) bot_le).trans
    reserve_caps.1)

theorem secret_cap (H : Fits p) :
    (p.n:ℝ≥0∞) * secretLoss ≤ ENNReal.ofReal (1/2^8177) :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr H.dimension) bot_le).trans reserve_caps.2

theorem small_setup : setupLaw small none ≤ ENNReal.ofReal (1/2^4186) :=
  setup_cap small_fits rfl (by rw [small_layout.1]; decide)

theorem noisy_setup : setupLaw smallNoisy none ≤ ENNReal.ofReal (1/2^4186) :=
  setup_cap noisy_fits rfl (by rw [noisy_layout.1]; decide)

theorem calendar_setup : setupLaw calendar none ≤ ENNReal.ofReal (1/2^4186) :=
  setup_cap calendar_fits rfl (by rw [calendar_layout.1]; decide)

theorem small_enc : encRisk small ≤ ENNReal.ofReal (1/2^8177) := by
  refine (enc_bound _).trans ?_
  rw [small_layout.2, Nat.cast_zero, zero_mul, add_zero]
  exact secret_cap small_fits

theorem calendar_enc : encRisk calendar ≤ ENNReal.ofReal (1/2^8177) := by
  refine (enc_bound _).trans ?_
  rw [calendar_loss, mul_zero, add_zero]
  exact secret_cap calendar_fits

/-- A lower estimate using the product with the opposite-sign binomial.
This avoids expanding the 119,296th power during kernel checking. -/
theorem bernoulli_lower (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) :
    ENNReal.ofReal (n*a/(1+n*a)) ≤ 1 - (1 - ENNReal.ofReal a)^n := by
  have h : (1+n*a)*(1-a)^n ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith : -2 ≤ a) n)
      (pow_nonneg (sub_nonneg.mpr h1) n)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr h1)) (by nlinarith)
  have he : n*a/(1+n*a) ≤ 1 - (1-a)^n := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [h]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ha,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr h1),
    ← ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr h1) _)]
  exact ENNReal.ofReal_le_ofReal he

set_option exponentiation.threshold 9000 in
theorem noisy_enc :
    ENNReal.ofReal (5885014697/10^22) ≤ encRisk smallNoisy ∧
    encRisk smallNoisy ≤ ENNReal.ofReal (5885014698/10^22) := by
  constructor
  · refine le_trans ?_ (enc_lower _)
    rw [noisy_loss, noisy_layout.2]
    refine le_trans ?_ (bernoulli_lower _ (by norm_num) (by norm_num))
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · refine (enc_bound _).trans ((add_le_add (secret_cap noisy_fits) le_rfl).trans ?_)
    rw [noisy_loss, noisy_layout.2, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

#print axioms small_setup
#print axioms noisy_setup
#print axioms calendar_setup
#print axioms small_enc
#print axioms noisy_enc
#print axioms calendar_enc
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

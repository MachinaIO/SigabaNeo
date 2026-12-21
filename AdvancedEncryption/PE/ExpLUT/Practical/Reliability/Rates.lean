import PE.ExpLUT.Practical.Reliability.Encryption
import PE.ExpLUT.Practical.Reliability.Product

/-! Exact fair encryption failure and public slot counts. The event is the
same for all input bits, attributes and public keys. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open ExpLUTSaved

def encRisk (p : Params) :=
  chance (fair (encBits p)) (fun w => ¬(secretOK p w ∧ errorsOK p w))

def secretLoss := (((1 : ℕ) : ℝ≥0∞) / (2^64 : ℕ))^128

def freshLoss (p : Params) := chance (fair db) (fun w => ¬within p.errorCutoff w)

theorem enc_failure (hs : p.sigmaChi = 0 ∨ p.sigmaChi = chi)
    (x : Attr p) (b : Bool) (K : PK p) :
    ((fair (encBits p)).map (enc factors x b K)) none = encRisk p := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine chance_eq (ok := fun w => enc factors x b K w = none) _ ?_
  intro w
  rw [← enc_iff x b K hs, not_ne_iff]

/-- All of the reserved words are independent under the fair tape. The
second exponent is zero when fresh noise is disabled. -/
theorem enc_exact (p : Params) :
    encRisk p = 1 - (1-secretLoss)^p.n * (1-freshLoss p)^noiseSlots p := by
  have h : chance (fair ub) (fun w => ¬available 1 w) = secretLoss :=
    available_mass 1 (by decide)
  rw [encRisk, chance_not, enc_layout, secretOK, errorsOK, two_regions, h]
  rfl

theorem enc_bound (p : Params) :
    encRisk p ≤ p.n * secretLoss + noiseSlots p * freshLoss p := by
  rw [encRisk, chance, enc_layout]
  refine (MeasureTheory.measure_mono
    (show {w | ¬ (secretOK p w ∧ errorsOK p w)} ⊆
      {w | ¬secretOK p w} ∪ {w | ¬errorsOK p w} from ?_)).trans
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_))
  · intro w h
    exact not_and_or.mp h
  · exact slots_bound _ (a := 0) (n := p.n) (by rw [zero_add]; omega)
      (available_mass 1 (by decide)).le
  · exact slots_bound _ (a := p.n*ub) (n := noiseSlots p) le_rfl le_rfl

theorem enc_lower (p : Params) :
    1 - (1-freshLoss p)^noiseSlots p ≤ encRisk p := by
  rw [enc_exact]
  exact tsub_le_tsub_left (mul_le_of_le_one_left' (pow_le_one₀ bot_le tsub_le_self)) 1

theorem count_layout (p : Params) (h n m' : ℕ) (hh : p.helperIndices.length = h)
    (hpub : (p.mBar + 4*p.mB + 2 + 2*m p + 2*(h*m p) + p.ell*m p +
      4*companions p) * p.qPrimes.length * p.n = n)
    (herr : (if p.sigmaChi = 0 then 0 else
      (p.mB+1+m p+h*m p+p.ell*m p+companions p)*p.n) = m') :
    publicSlots p = n ∧ noiseSlots p = m' := by
  unfold publicSlots SetupNet.count noiseSlots EncNet.groupCount helpers
  rw [hh]
  exact ⟨hpub,herr⟩

theorem helpers_count (p : Params) (h : ℕ) (hh : p.helperExponents.length = h) :
    p.helperIndices.length = h := by
  rw [Params.helperIndices, List.length_mergeSort, List.length_map, hh]

theorem small_layout : publicSlots small = 3288320 ∧ noiseSlots small = 0 := by
  exact count_layout small 3 _ _ (helpers_count small 3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem noisy_layout : publicSlots smallNoisy = 3288320 ∧ noiseSlots smallNoisy = 119296 := by
  exact count_layout smallNoisy 3 _ _ (helpers_count smallNoisy 3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem calendar_layout : publicSlots calendar = 229975818240 ∧ noiseSlots calendar = 3878944768 := by
  exact count_layout calendar 45 _ _ (helpers_count calendar 45 (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem noisy_loss : freshLoss smallNoisy = ENNReal.ofReal (91/2^64) := by
  change (fair db).toOuterMeasure {w | ¬within 27 w} = _
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  simpa only [ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    Nat.cast_pow, Nat.cast_ofNat] using noisy_mass

theorem calendar_loss : freshLoss calendar = 0 := calendar_mass

theorem small_exact : encRisk small = 1 - (1-secretLoss)^16 := by
  rw [enc_exact, small_layout.2, pow_zero, mul_one]
  rfl

theorem noisy_exact :
    encRisk smallNoisy = 1 - (1-secretLoss)^16 * (1 - ENNReal.ofReal (91/2^64))^119296 := by
  rw [enc_exact, noisy_layout.2, noisy_loss]
  rfl

theorem calendar_exact : encRisk calendar = 1 - (1-secretLoss)^32768 := by
  rw [enc_exact, calendar_loss, tsub_zero, one_pow, mul_one]
  rfl

#print axioms enc_failure
#print axioms enc_exact
#print axioms enc_bound
#print axioms small_exact
#print axioms noisy_exact
#print axioms calendar_exact
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

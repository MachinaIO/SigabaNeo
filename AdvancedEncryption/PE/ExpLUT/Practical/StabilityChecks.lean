import PE.ExpLUT.Practical.Stability.Offline
import PE.ExpLUT.Practical.Stability.Obstruction
import PE.ExpLUT.Practical.ScalarChecks

/-! Variable-error transfer for the prescribed profiles. The stronger
uniform linearization premise at the strict budget fails for all three. -/
namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000

open PreimageSampling SpectralSampler ConcreteTV

theorem tiny {p : Params} {u : Accuracy} (h : charge p u ≤ ε) : u.c ≤ 1/2^47 := by
  unfold charge ε at h
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (p.mB*p.n)) u.nonneg]


open BlockSampler FinitePE
set_option maxRecDepth 6000

-- Illustrative Q64.64 allowances. Theorems using them still require
-- SourceBounds, including the Fourier frame and model estimates.
def compactAllowance : Accuracy :=
  ⟨1/2^27, 1/2^31, by norm_num, by norm_num, by norm_num, by norm_num⟩

def calendarAllowance : Accuracy :=
  ⟨1/8, 1/2^31, by norm_num, by norm_num, by norm_num, by norm_num⟩

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_sizes : Sizes smallProfile 140000 := by
  refine ⟨rfl, ?_, by decide +kernel, ?_, ?_, ?_⟩
  · change 16 ≤ (trapdoorStdDev:ℝ)^2
    norm_num [trapdoorStdDev]
  · unfold variance
    exact_mod_cast (show 128 * (140000:ℚ)^2 ≤ small.sigma ^ 2 by decide +kernel)
  · unfold variance
    exact_mod_cast (show (2*small.sigma)^2 ≤ grid^2 / 4 by decide +kernel)
  · have h : (32:ℚ) ≤ smallProfile.gadgetStd := by decide +kernel
    have hr : (32:ℝ) ≤ smallProfile.gadgetStd := by exact_mod_cast h
    unfold variance
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
      (sq_nonneg (smallProfile.gadgetStd : ℝ))]

theorem small_obstruction (I : Input small) (C : Transform small) {u : Accuracy}
    (h : charge small u ≤ ε) : ¬ErrorBound u I smallProfile C := by
  apply tiny_impossible I smallProfile ⟨0,by decide⟩ ⟨4,by decide⟩ (tiny h) rfl rfl rfl
  · apply bottom_large _ rfl
    · exact_mod_cast (show 1500000 ≤ small.sigma ∧ small.sigma ≤ 2^29 by decide +kernel)
    · exact_mod_cast (show |smallProfile.roundingStd| ≤ 5 by decide +kernel)
    · exact_mod_cast (show |smallProfile.gadgetStd| ≤ 20000 by decide +kernel)
  · intro j
    apply root_band _ 3 _ small_table
    have eq : ((2*j.val+1)*4) % 32 % 8 = 4 := by omega
    change (↑(((2*j.val+1)*4) % 32 % 8) : ℝ) * ConcreteSpectral.angle 3 = _
    rw [eq, ConcreteSpectral.angle]
    norm_num
    ring

theorem small_source_obstruction (I : Input small) {u : Accuracy} (h : charge small u ≤ ε)
    (γ s : ℝ) : ¬SourceBounds I smallProfile u 140000 γ s := by
  intro b
  exact small_obstruction I _ h (center_source I _ rfl rfl b.online)

theorem small_stability (I : Input small) (hd : Domain I smallProfile)
    (u : Accuracy) (B : Transform small) (hc : ErrorBound u I smallProfile (perUnit B))
    (he : Residual u I smallProfile B 140000) :
    CloseTo (untruncated (scheme I smallProfile))
      (Convolution.reference smallProfile.gadgetStd I.T) (ENNReal.ofReal (charge small u)) :=
  scaled I _ small_sizes hd B hc he

theorem small_column (I : Input small) (hd : Domain I smallProfile)
    (u : Accuracy) (B : Transform small) (hc : ErrorBound u I smallProfile (perUnit B))
    (he : Residual u I smallProfile B 140000) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (columnCharge small u)) :=
  column I _ small_sizes hd B hc he rfl small_gpv_width (by decide +kernel)
    small_surrogate _ (small_trials I)

theorem small_source (I : Input small) (hd : Domain I smallProfile)
    (u : Accuracy) {γ s : ℝ} (h : SourceBounds I smallProfile u 140000 γ s) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (columnCharge small u)) :=
  source_column I _ small_sizes hd small_surrogate h rfl small_gpv_width
    (by decide +kernel) _ (small_trials I)

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_sizes : Sizes noisyProfile 140000 := by
  refine ⟨rfl, ?_, by decide +kernel, ?_, ?_, ?_⟩
  · change 16 ≤ (trapdoorStdDev:ℝ)^2
    norm_num [trapdoorStdDev]
  · unfold variance
    exact_mod_cast (show 128 * (140000:ℚ)^2 ≤ smallNoisy.sigma ^ 2 by decide +kernel)
  · unfold variance
    exact_mod_cast (show (2*smallNoisy.sigma)^2 ≤ grid^2 / 4 by decide +kernel)
  · have h : (32:ℚ) ≤ noisyProfile.gadgetStd := by decide +kernel
    have hr : (32:ℝ) ≤ noisyProfile.gadgetStd := by exact_mod_cast h
    unfold variance
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
      (sq_nonneg (noisyProfile.gadgetStd : ℝ))]

theorem noisy_obstruction (I : Input smallNoisy) (C : Transform smallNoisy) {u : Accuracy}
    (h : charge smallNoisy u ≤ ε) : ¬ErrorBound u I noisyProfile C := by
  apply tiny_impossible I noisyProfile ⟨0,by decide⟩ ⟨4,by decide⟩ (tiny h) rfl rfl rfl
  · apply bottom_large _ rfl
    · exact_mod_cast (show 1500000 ≤ smallNoisy.sigma ∧ smallNoisy.sigma ≤ 2^29 by decide +kernel)
    · exact_mod_cast (show |noisyProfile.roundingStd| ≤ 5 by decide +kernel)
    · exact_mod_cast (show |noisyProfile.gadgetStd| ≤ 20000 by decide +kernel)
  · intro j
    apply root_band _ 3 _ noisy_table
    have eq : ((2*j.val+1)*4) % 32 % 8 = 4 := by omega
    change (↑(((2*j.val+1)*4) % 32 % 8) : ℝ) * ConcreteSpectral.angle 3 = _
    rw [eq, ConcreteSpectral.angle]
    norm_num
    ring

theorem noisy_source_obstruction (I : Input smallNoisy) {u : Accuracy} (h : charge smallNoisy u ≤ ε)
    (γ s : ℝ) : ¬SourceBounds I noisyProfile u 140000 γ s := by
  intro b
  exact noisy_obstruction I _ h (center_source I _ rfl rfl b.online)

theorem noisy_stability (I : Input smallNoisy) (hd : Domain I noisyProfile)
    (u : Accuracy) (B : Transform smallNoisy) (hc : ErrorBound u I noisyProfile (perUnit B))
    (he : Residual u I noisyProfile B 140000) :
    CloseTo (untruncated (scheme I noisyProfile))
      (Convolution.reference noisyProfile.gadgetStd I.T) (ENNReal.ofReal (charge smallNoisy u)) :=
  scaled I _ noisy_sizes hd B hc he

theorem noisy_column (I : Input smallNoisy) (hd : Domain I noisyProfile)
    (u : Accuracy) (B : Transform smallNoisy) (hc : ErrorBound u I noisyProfile (perUnit B))
    (he : Residual u I noisyProfile B 140000) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (columnCharge smallNoisy u)) :=
  column I _ noisy_sizes hd B hc he rfl noisy_gpv_width (by decide +kernel)
    noisy_surrogate _ (noisy_trials I)

theorem noisy_source (I : Input smallNoisy) (hd : Domain I noisyProfile)
    (u : Accuracy) {γ s : ℝ} (h : SourceBounds I noisyProfile u 140000 γ s) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (columnCharge smallNoisy u)) :=
  source_column I _ noisy_sizes hd noisy_surrogate h rfl noisy_gpv_width
    (by decide +kernel) _ (noisy_trials I)

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_sizes : Sizes calendarProfile 35000000 := by
  refine ⟨rfl, ?_, by decide +kernel, ?_, ?_, ?_⟩
  · change 16 ≤ (trapdoorStdDev:ℝ)^2
    norm_num [trapdoorStdDev]
  · unfold variance
    exact_mod_cast (show 128 * (35000000:ℚ)^2 ≤ calendar.sigma ^ 2 by decide +kernel)
  · unfold variance
    exact_mod_cast (show (2*calendar.sigma)^2 ≤ grid^2 / 4 by decide +kernel)
  · have h : (32:ℚ) ≤ calendarProfile.gadgetStd := by decide +kernel
    have hr : (32:ℝ) ≤ calendarProfile.gadgetStd := by exact_mod_cast h
    unfold variance
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
      (sq_nonneg (calendarProfile.gadgetStd : ℝ))]

theorem calendar_obstruction (I : Input calendar) (C : Transform calendar) {u : Accuracy}
    (h : charge calendar u ≤ ε) : ¬ErrorBound u I calendarProfile C := by
  apply tiny_impossible I calendarProfile ⟨0,by decide⟩ ⟨8192,by decide⟩ (tiny h) rfl rfl rfl
  · apply bottom_large _ rfl
    · exact_mod_cast (show 1500000 ≤ calendar.sigma ∧ calendar.sigma ≤ 2^29 by decide +kernel)
    · exact_mod_cast (show |calendarProfile.roundingStd| ≤ 5 by decide +kernel)
    · exact_mod_cast (show |calendarProfile.gadgetStd| ≤ 20000 by decide +kernel)
  · intro j
    apply root_band _ 14 _ calendar_table
    have eq : ((2*j.val+1)*8192) % 65536 % 16384 = 8192 := by omega
    change (↑(((2*j.val+1)*8192) % 65536 % 16384) : ℝ) * ConcreteSpectral.angle 14 = _
    rw [eq, ConcreteSpectral.angle]
    norm_num
    ring

theorem calendar_source_obstruction (I : Input calendar) {u : Accuracy} (h : charge calendar u ≤ ε)
    (γ s : ℝ) : ¬SourceBounds I calendarProfile u 35000000 γ s := by
  intro b
  exact calendar_obstruction I _ h (center_source I _ rfl rfl b.online)

theorem calendar_stability (I : Input calendar) (hd : Domain I calendarProfile)
    (u : Accuracy) (B : Transform calendar) (hc : ErrorBound u I calendarProfile (perUnit B))
    (he : Residual u I calendarProfile B 35000000) :
    CloseTo (untruncated (scheme I calendarProfile))
      (Convolution.reference calendarProfile.gadgetStd I.T) (ENNReal.ofReal (charge calendar u)) :=
  scaled I _ calendar_sizes hd B hc he

theorem calendar_column (I : Input calendar) (hd : Domain I calendarProfile)
    (u : Accuracy) (B : Transform calendar) (hc : ErrorBound u I calendarProfile (perUnit B))
    (he : Residual u I calendarProfile B 35000000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (columnCharge calendar u)) :=
  column I _ calendar_sizes hd B hc he rfl calendar_gpv_width (by decide +kernel)
    calendar_surrogate _ (calendar_trials I)

theorem calendar_source (I : Input calendar) (hd : Domain I calendarProfile)
    (u : Accuracy) {γ s : ℝ} (h : SourceBounds I calendarProfile u 35000000 γ s) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (columnCharge calendar u)) :=
  source_column I _ calendar_sizes hd calendar_surrogate h rfl calendar_gpv_width
    (by decide +kernel) _ (calendar_trials I)

theorem small_budget (I : Input small) (hd : Domain I smallProfile)
    {γ s : ℝ} (h : SourceBounds I smallProfile compactAllowance 140000 γ s) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (1/2^15)) := by
  apply (small_source I hd _ h).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCharge, calls, charge, ε, compactAllowance, Params.mB, small])

theorem noisy_budget (I : Input smallNoisy) (hd : Domain I noisyProfile)
    {γ s : ℝ} (h : SourceBounds I noisyProfile compactAllowance 140000 γ s) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (1/2^15)) := by
  apply (noisy_source I hd _ h).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCharge, calls, charge, ε, compactAllowance, Params.mB, smallNoisy, small])

theorem calendar_budget (I : Input calendar) (hd : Domain I calendarProfile)
    {γ s : ℝ} (h : SourceBounds I calendarProfile calendarAllowance 35000000 γ s) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (1/6)) := by
  apply (calendar_source I hd _ h).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCharge, calls, charge, ε, calendarAllowance, Params.mB, calendar])

end
end AdvancedEncryption.ExpLUT.Practical.Stability

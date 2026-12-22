import PE.ExpLUT.Practical.SourceChecks
import PE.ExpLUT.Practical.Source.Profiles

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}

open BlockSampler
set_option maxRecDepth 6000

theorem admitted_zero (P : Profile p) (s : ℝ) : Admitted P 0 s :=
  (check_zero P s 0).spectrum

variable {N : ℕ} {u : Accuracy}

theorem verified_conditions (v : Verified P s U u N) (a : Admitted P I.T s)
    (hs : Surrogate P) :
    Domain I P ∧ ErrorBound u I P (perUnit (matrix I P)) ∧ Residual u I P (matrix I P) N :=
  (general_conditions v.costs (v.check _ a) hs.whiteGrid hs.seed).2

theorem verified_stability [NeZero p.q] (I : Input p) {M : ℕ}
    (v : Verified P s U u N) (a : Admitted P I.T s) (sz : Sizes P M) (hs : Surrogate P) :
    CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (tightCharge p u)) := by
  obtain ⟨⟨_,room,ho⟩,_,hc,he⟩ := general_conditions v.costs (v.check _ a) hs.whiteGrid hs.seed
  exact scaled_tight I P sz ho room _ hc he

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_calibrated : Verified smallProfile 340 1600 smallGeneral 227700 :=
  small_numbers _ rfl rfl rfl rfl rfl rfl rfl small_table_bound

theorem small_general_conditions (I : Input small) (ha : Admitted smallProfile I.T 340) :
    Domain I smallProfile ∧ ErrorBound smallGeneral I smallProfile (perUnit (matrix I smallProfile)) ∧
    Residual smallGeneral I smallProfile (matrix I smallProfile) 227700 :=
  verified_conditions small_calibrated ha small_surrogate

theorem small_general_stability (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (untruncated (scheme I smallProfile)) (Convolution.reference smallProfile.gadgetStd I.T)
      (ENNReal.ofReal (tightCharge small smallGeneral)) :=
  verified_stability I small_calibrated ha small_sizes small_surrogate

theorem small_general_finite (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (tightColumn small smallGeneral)) :=
  column_tight I _ small_sizes (small_general_conditions I ha).1 (small_general_stability I ha)
    rfl small_gpv_width (by decide +kernel) small_surrogate _ (small_trials I)

theorem small_general_tv (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (35/10^11)) := by
  apply (small_general_finite I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [tightColumn, calls, tightCharge, ε, smallGeneral, Params.mB, small])

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_calibrated : Verified noisyProfile 340 1600 smallGeneral 227700 :=
  small_numbers _ rfl rfl rfl rfl rfl rfl rfl noisy_table_bound

theorem noisy_general_conditions (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    Domain I noisyProfile ∧ ErrorBound smallGeneral I noisyProfile (perUnit (matrix I noisyProfile)) ∧
    Residual smallGeneral I noisyProfile (matrix I noisyProfile) 227700 :=
  verified_conditions noisy_calibrated ha noisy_surrogate

theorem noisy_general_stability (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (untruncated (scheme I noisyProfile)) (Convolution.reference noisyProfile.gadgetStd I.T)
      (ENNReal.ofReal (tightCharge smallNoisy smallGeneral)) :=
  verified_stability I noisy_calibrated ha noisy_sizes noisy_surrogate

theorem noisy_general_finite (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (tightColumn smallNoisy smallGeneral)) :=
  column_tight I _ noisy_sizes (noisy_general_conditions I ha).1 (noisy_general_stability I ha)
    rfl noisy_gpv_width (by decide +kernel) noisy_surrogate _ (noisy_trials I)

theorem noisy_general_tv (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (35/10^11)) := by
  apply (noisy_general_finite I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [tightColumn, calls, tightCharge, ε, smallGeneral, Params.mB, smallNoisy, small])

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_calibrated : Verified calendarProfile 21000 116000 calendarGeneral 78050000 :=
  calendar_numbers _ rfl rfl rfl rfl rfl rfl rfl calendar_table_bound

theorem calendar_general_conditions (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    Domain I calendarProfile ∧ ErrorBound calendarGeneral I calendarProfile (perUnit (matrix I calendarProfile)) ∧
    Residual calendarGeneral I calendarProfile (matrix I calendarProfile) 78050000 :=
  verified_conditions calendar_calibrated ha calendar_surrogate

theorem calendar_general_stability (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (untruncated (scheme I calendarProfile)) (Convolution.reference calendarProfile.gadgetStd I.T)
      (ENNReal.ofReal (tightCharge calendar calendarGeneral)) :=
  verified_stability I calendar_calibrated ha calendar_sizes calendar_surrogate

theorem calendar_general_finite (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (tightColumn calendar calendarGeneral)) :=
  column_tight I _ calendar_sizes (calendar_general_conditions I ha).1 (calendar_general_stability I ha)
    rfl calendar_gpv_width (by decide +kernel) calendar_surrogate _ (calendar_trials I)

theorem calendar_general_tv (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (61/1000)) := by
  apply (calendar_general_finite I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [tightColumn, calls, tightCharge, ε, calendarGeneral, Params.mB, calendar])

end
end AdvancedEncryption.ExpLUT.Practical.Source

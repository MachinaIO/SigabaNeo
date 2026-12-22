import PE.ExpLUT.Practical.Source.Estimates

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

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_admission (T : Trap small) (W : Witness small.n small.tau)
    (h : verify smallW 340 (centered T) W = true) : Admitted smallProfile T 340 := by
  have hx := verify_sound (P := smallProfile) incl_small rfl rfl T W h
  norm_num only [Rat.cast_ofNat] at hx
  exact hx

theorem small_source_conditions (I : Input small) (ha : Admitted smallProfile I.T 340) :
    Sharp I smallProfile smallFinal 227700 :=
  small_estimates I _ rfl rfl rfl rfl rfl rfl rfl small_table_bound small_mean ha small_surrogate

theorem small_comparison (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (untruncated (scheme I smallProfile)) (Convolution.reference smallProfile.gadgetStd I.T)
      (ENNReal.ofReal (cost smallFinal (1614/10^15))) :=
  scaled_sharp I _ small_sizes (small_source_conditions I ha) width_ok small_final_budget

theorem small_perturbation_tv (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (untruncated (scheme I smallProfile)) (Convolution.reference smallProfile.gadgetStd I.T)
      (ENNReal.ofReal (494/10^14)) := by
  apply (small_comparison I ha).mono
  exact ENNReal.ofReal_le_ofReal (by norm_num [cost,smallFinal])

theorem small_finite_comparison (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (columnCost small (cost smallFinal (1614/10^15)))) :=
  column_with_fee (fee := (cost smallFinal (1614/10^15))) (by norm_num [cost,smallFinal])
    I _ small_sizes (small_source_conditions I ha).2.1 (small_comparison I ha)
    rfl small_gpv_width (by decide +kernel) small_surrogate _ (small_trials I)

theorem small_column_tv (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (229/10^13)) := by
  apply (small_finite_comparison I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCost, calls, cost, ε, smallFinal, Params.mB, small])

theorem small_verified_tv (I : Input small) (W : Witness small.n small.tau)
    (h : verify smallW 340 (centered I.T) W = true) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (229/10^13)) :=
  small_column_tv I (small_admission I.T W h)

theorem noisy_final_budget : Budget smallNoisy smallFinal (1614/10^15) := by
  constructor <;> norm_num [smallFinal,smooth,meanLoss,Coordinate,Params.mB,smallNoisy,small]

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_admission (T : Trap smallNoisy) (W : Witness smallNoisy.n smallNoisy.tau)
    (h : verify smallW 340 (centered T) W = true) : Admitted noisyProfile T 340 := by
  have hx := verify_sound (P := noisyProfile) incl_small rfl rfl T W h
  norm_num only [Rat.cast_ofNat] at hx
  exact hx

theorem noisy_source_conditions (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    Sharp I noisyProfile smallFinal 227700 :=
  small_estimates I _ rfl rfl rfl rfl rfl rfl rfl noisy_table_bound noisy_mean ha noisy_surrogate

theorem noisy_comparison (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (untruncated (scheme I noisyProfile)) (Convolution.reference noisyProfile.gadgetStd I.T)
      (ENNReal.ofReal (cost smallFinal (1614/10^15))) :=
  scaled_sharp I _ noisy_sizes (noisy_source_conditions I ha) width_ok noisy_final_budget

theorem noisy_perturbation_tv (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (untruncated (scheme I noisyProfile)) (Convolution.reference noisyProfile.gadgetStd I.T)
      (ENNReal.ofReal (494/10^14)) := by
  apply (noisy_comparison I ha).mono
  exact ENNReal.ofReal_le_ofReal (by norm_num [cost,smallFinal])

theorem noisy_finite_comparison (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (columnCost smallNoisy (cost smallFinal (1614/10^15)))) :=
  column_with_fee (fee := (cost smallFinal (1614/10^15))) (by norm_num [cost,smallFinal])
    I _ noisy_sizes (noisy_source_conditions I ha).2.1 (noisy_comparison I ha)
    rfl noisy_gpv_width (by decide +kernel) noisy_surrogate _ (noisy_trials I)

theorem noisy_column_tv (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (229/10^13)) := by
  apply (noisy_finite_comparison I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCost, calls, cost, ε, smallFinal, Params.mB, smallNoisy, small])

theorem noisy_verified_tv (I : Input smallNoisy) (W : Witness smallNoisy.n smallNoisy.tau)
    (h : verify smallW 340 (centered I.T) W = true) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (229/10^13)) :=
  noisy_column_tv I (noisy_admission I.T W h)

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_admission (T : Trap calendar) (W : Witness calendar.n calendar.tau)
    (h : verify calendarW 21000 (centered T) W = true) : Admitted calendarProfile T 21000 := by
  have hx := verify_sound (P := calendarProfile) incl_calendar rfl rfl T W h
  norm_num only [Rat.cast_ofNat] at hx
  exact hx

theorem calendar_source_conditions (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    Sharp I calendarProfile calendarFinal 78050000 :=
  calendar_estimates I _ rfl rfl rfl rfl rfl rfl rfl calendar_table_bound calendar_mean ha calendar_surrogate

theorem calendar_comparison (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (untruncated (scheme I calendarProfile)) (Convolution.reference calendarProfile.gadgetStd I.T)
      (ENNReal.ofReal (cost calendarFinal (2674/10^9))) :=
  scaled_sharp I _ calendar_sizes (calendar_source_conditions I ha) width_ok calendar_final_budget

theorem calendar_perturbation_tv (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (untruncated (scheme I calendarProfile)) (Convolution.reference calendarProfile.gadgetStd I.T)
      (ENNReal.ofReal (569/10^8)) := by
  apply (calendar_comparison I ha).mono
  exact ENNReal.ofReal_le_ofReal (by norm_num [cost,calendarFinal])

theorem calendar_finite_comparison (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (columnCost calendar (cost calendarFinal (2674/10^9)))) :=
  column_with_fee (fee := (cost calendarFinal (2674/10^9))) (by norm_num [cost,calendarFinal])
    I _ calendar_sizes (calendar_source_conditions I ha).2.1 (calendar_comparison I ha)
    rfl calendar_gpv_width (by decide +kernel) calendar_surrogate _ (calendar_trials I)

theorem calendar_column_tv (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (576/10^8)) := by
  apply (calendar_finite_comparison I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCost, calls, cost, ε, calendarFinal, Params.mB, calendar])

theorem calendar_verified_tv (I : Input calendar) (W : Witness calendar.n calendar.tau)
    (h : verify calendarW 21000 (centered I.T) W = true) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (576/10^8)) :=
  calendar_column_tv I (calendar_admission I.T W h)

end
end AdvancedEncryption.ExpLUT.Practical.Source

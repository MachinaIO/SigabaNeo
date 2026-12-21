import PE.ExpLUT.Practical.AdmissionChecks
import PE.ExpLUT.Practical.Source.Average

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

theorem averaged [NeZero p.q] {M N : ℕ} {u : Accuracy} {c C : ℝ}
    (I : Input p) (P : Profile p) (sz : Sizes P M) (hh : Sharp I P u N)
    (hw : 20.9 ≤ variance P.roundingStd) (hb : Budget p u C) (hp : 0 < c) (hm : MeanBound I P c) :
    CloseTo (untruncated (scheme I P)) (Convolution.reference P.gadgetStd I.T)
      (ENNReal.ofReal (avgCost c C)) :=
  from_center I P sz hh hp hb (center_average I P sz.grid_eq hw sz.dim hh.2.2.1 hp hm)

theorem small_avg_cond (I : Input p) (P : Profile p) (hf : bits P = 64) (hs : p.sigma = small.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (1024+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 16) (hm : p.mBar = 126) (hk : p.tau = 21)
    (ht : Table P 3 (4/10^18))
    (r : Admitted P I.T 340) (hsu : Surrogate P) :
    MeanBound I P (427/10^14) := by
  have a := small_numbers P hf hs hr hg hn hm hk ht
  have hx := (small_raw P hf hs hr hg).2.2.1
  refine mean_bound (b := 2613000000000) (t := (16/10^18)) (small_core P hf hs hr hg hn hm hk).1
    (a.check _ r) ?_ (by norm_num) ht (by norm_num [hn]) (by norm_num) (by norm_num)
    hsu.whiteGrid hsu.seed ?_
  · norm_num [pre,localCost,variance,hs,hr,small,trapdoorStdDev]
  · norm_num [fixedLoss,linearLoss,Params.mB,hm,hk,hn,blockCap,hx,LDL.ulp,hf,ε]

theorem calendar_avg_cond (I : Input p) (P : Profile p) (hf : bits P = 64) (hs : p.sigma = calendar.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 32768) (hm : p.mBar = 265) (hk : p.tau = 30)
    (ht : Table P 14 (16/10^14))
    (r : Admitted P I.T 21000) (hsu : Surrogate P) :
    MeanBound I P (68/10^9) := by
  have a := calendar_numbers P hf hs hr hg hn hm hk ht
  have hx := (calendar_raw P hf hs hr hg).2.2.1
  refine mean_bound (b := 161300000000000000) (t := (29/10^12)) (calendar_core P hf hs hr hg hn hm hk).1
    (a.check _ r) ?_ (by norm_num) ht (by norm_num [hn]) (by norm_num) (by norm_num)
    hsu.whiteGrid hsu.seed ?_
  · norm_num [pre,localCost,variance,hs,hr,calendar,trapdoorStdDev]
  · norm_num [fixedLoss,linearLoss,Params.mB,hm,hk,hn,blockCap,hx,LDL.ulp,hf,ε]

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_average (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (untruncated (scheme I smallProfile)) (Convolution.reference smallProfile.gadgetStd I.T)
      (ENNReal.ofReal (avgCost (427/10^14) (1614/10^15))) :=
  averaged I _ small_sizes (small_source_conditions I ha) width_ok small_final_budget (by norm_num)
    (small_avg_cond I _ rfl rfl rfl rfl rfl rfl rfl small_table_bound ha small_surrogate)

theorem small_source_tv (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (untruncated (scheme I smallProfile)) (Convolution.reference smallProfile.gadgetStd I.T)
      (ENNReal.ofReal (228/10^14)) := by
  apply (small_average I ha).mono
  exact ENNReal.ofReal_le_ofReal (by norm_num [avgCost])

theorem small_source_charge (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (columnCost small (avgCost (427/10^14) (1614/10^15)))) :=
  column_with_fee (fee := (avgCost (427/10^14) (1614/10^15))) (by norm_num [avgCost])
    I _ small_sizes (small_source_conditions I ha).2.1 (small_average I ha)
    rfl small_gpv_width (by decide +kernel) small_surrogate _ (small_trials I)

theorem small_source_column (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (203/10^13)) := by
  apply (small_source_charge I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCost, calls, avgCost, ε, Params.mB, small])

theorem small_certified_column (I : Input small) (W : Witness small.n small.tau)
    (h : verify smallW 340 (centered I.T) W = true) :
    CloseTo (FiniteSampler.column I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (203/10^13)) :=
  small_source_column I (small_admission I.T W h)

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_average (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (untruncated (scheme I noisyProfile)) (Convolution.reference noisyProfile.gadgetStd I.T)
      (ENNReal.ofReal (avgCost (427/10^14) (1614/10^15))) :=
  averaged I _ noisy_sizes (noisy_source_conditions I ha) width_ok noisy_final_budget (by norm_num)
    (small_avg_cond I _ rfl rfl rfl rfl rfl rfl rfl noisy_table_bound ha noisy_surrogate)

theorem noisy_source_tv (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (untruncated (scheme I noisyProfile)) (Convolution.reference noisyProfile.gadgetStd I.T)
      (ENNReal.ofReal (228/10^14)) := by
  apply (noisy_average I ha).mono
  exact ENNReal.ofReal_le_ofReal (by norm_num [avgCost])

theorem noisy_source_charge (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (columnCost smallNoisy (avgCost (427/10^14) (1614/10^15)))) :=
  column_with_fee (fee := (avgCost (427/10^14) (1614/10^15))) (by norm_num [avgCost])
    I _ noisy_sizes (noisy_source_conditions I ha).2.1 (noisy_average I ha)
    rfl noisy_gpv_width (by decide +kernel) noisy_surrogate _ (noisy_trials I)

theorem noisy_source_column (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (203/10^13)) := by
  apply (noisy_source_charge I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCost, calls, avgCost, ε, Params.mB, smallNoisy, small])

theorem noisy_certified_column (I : Input smallNoisy) (W : Witness smallNoisy.n smallNoisy.tau)
    (h : verify smallW 340 (centered I.T) W = true) :
    CloseTo (FiniteSampler.column I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (203/10^13)) :=
  noisy_source_column I (noisy_admission I.T W h)

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_average (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (untruncated (scheme I calendarProfile)) (Convolution.reference calendarProfile.gadgetStd I.T)
      (ENNReal.ofReal (avgCost (68/10^9) (2674/10^9))) :=
  averaged I _ calendar_sizes (calendar_source_conditions I ha) width_ok calendar_final_budget (by norm_num)
    (calendar_avg_cond I _ rfl rfl rfl rfl rfl rfl rfl calendar_table_bound ha calendar_surrogate)

theorem calendar_source_tv (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (untruncated (scheme I calendarProfile)) (Convolution.reference calendarProfile.gadgetStd I.T)
      (ENNReal.ofReal (2685/10^9)) := by
  apply (calendar_average I ha).mono
  exact ENNReal.ofReal_le_ofReal (by norm_num [avgCost])

theorem calendar_source_charge (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (columnCost calendar (avgCost (68/10^9) (2674/10^9)))) :=
  column_with_fee (fee := (avgCost (68/10^9) (2674/10^9))) (by norm_num [avgCost])
    I _ calendar_sizes (calendar_source_conditions I ha).2.1 (calendar_average I ha)
    rfl calendar_gpv_width (by decide +kernel) calendar_surrogate _ (calendar_trials I)

theorem calendar_source_column (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (2757/10^9)) := by
  apply (calendar_source_charge I ha).mono
  exact ENNReal.ofReal_le_ofReal (by
    norm_num [columnCost, calls, avgCost, ε, Params.mB, calendar])

theorem calendar_certified_column (I : Input calendar) (W : Witness calendar.n calendar.tau)
    (h : verify calendarW 21000 (centered I.T) W = true) :
    CloseTo (FiniteSampler.column I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (2757/10^9)) :=
  calendar_source_column I (calendar_admission I.T W h)
end
end AdvancedEncryption.ExpLUT.Practical.Source

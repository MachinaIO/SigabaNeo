import PE.ExpLUT.Practical.AdmissionRisk.Numbers

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

open Stability
variable {μ : PMF (Fin 121)}

theorem small_risk (h : Marginal μ) :
    risk smallProfile μ 340 ≤ ENNReal.ofReal (1/(2:ℝ)^36) := by
  have hf : bits smallProfile = 64 := rfl
  refine risk_bound (t := 16/10^18) (s₀ := (3399:ℝ)/10)
    (L := 10000000) (l := 10000000-185) (k := 185)
    small_table_bound (by decide +kernel) ?_ ?_ (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (numeric (p := small) (q := 3399) (r := 35) small_number) h
  · norm_num [small]
  · norm_num [whiteLoss,rawCap,hf,LDL.ulp,small]

theorem small_target (h : Marginal μ) :
    risk smallProfile μ 340 ≤ ENNReal.ofReal (1/(2:ℝ)^30) :=
  (small_risk h).trans (ENNReal.ofReal_le_ofReal (by norm_num))

theorem noisy_risk (h : Marginal μ) :
    risk noisyProfile μ 340 ≤ ENNReal.ofReal (1/(2:ℝ)^36) := by
  have hf : bits noisyProfile = 64 := rfl
  refine risk_bound (t := 16/10^18) (s₀ := (3399:ℝ)/10)
    (L := 10000000) (l := 10000000-185) (k := 185)
    noisy_table_bound (by decide +kernel) ?_ ?_ (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (numeric (p := smallNoisy) (q := 3399) (r := 35) small_number) h
  · norm_num [smallNoisy,small]
  · norm_num [whiteLoss,rawCap,hf,LDL.ulp,smallNoisy,small]

theorem noisy_target (h : Marginal μ) :
    risk noisyProfile μ 340 ≤ ENNReal.ofReal (1/(2:ℝ)^30) :=
  (noisy_risk h).trans (ENNReal.ofReal_le_ofReal (by norm_num))

theorem calendar_risk (h : Marginal μ) :
    risk calendarProfile μ 21000 ≤ ENNReal.ofReal (1/(2:ℝ)^47) := by
  have hf : bits calendarProfile = 64 := rfl
  refine risk_bound (t := 29/10^12) (s₀ := (209999:ℝ)/10)
    (L := 10000000) (l := 10000000-325) (k := 325)
    calendar_table_bound (by decide +kernel) ?_ ?_ (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (numeric (p := calendar) (q := 209999) (r := 46) calendar_number) h
  · norm_num [calendar]
  · norm_num [whiteLoss,rawCap,hf,LDL.ulp,calendar]

theorem calendar_target (h : Marginal μ) :
    risk calendarProfile μ 21000 ≤ ENNReal.ofReal (1/(2:ℝ)^40) :=
  (calendar_risk h).trans (ENNReal.ofReal_le_ofReal (by norm_num))

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

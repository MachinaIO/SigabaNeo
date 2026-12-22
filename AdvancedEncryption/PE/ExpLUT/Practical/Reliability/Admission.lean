import PE.ExpLUT.Practical.Reliability.Total
import PE.ExpLUT.Practical.AdmissionRiskChecks

/-! Unconditional spectral risk for the first region of the Setup tape. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open AdmissionRisk ConcreteSpectral SpectralSampler Source Stability

/- Integer comparisons using longer auxiliary walks retain the rounding
margin lost by taking a power-of-two probability at the intermediate step.
The walks occur only in the proof and use no protocol tape. -/
set_option maxRecDepth 20000 in
theorem short_arithmetic :
    ArithmeticAt 16 126 21 185 (10^10) (10^10-185) 3399 41630000000 := by
  unfold ArithmeticAt
  decide +kernel

set_option maxRecDepth 20000 in
theorem long_arithmetic :
    ArithmeticAt 32768 265 30 325 (10^10) (10^10-325) 209999 113880000000000 := by
  unfold ArithmeticAt
  decide +kernel

theorem cap_product {P : Profile p} {s b c : ℝ}
    (h : AdmissionRisk.risk P TrapLaw.symmetric s ≤ ENNReal.ofReal b)
    (h' : (1+1/10^9)*b ≤ c) :
    budget P s ≤ ENNReal.ofReal c := by
  unfold budget TrapLaw.overhead
  refine (mul_le_mul_of_nonneg_left h bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h'

theorem short_admission {P : Profile p} (hf : bits P = 64)
    (ht : Table P 3 (4/10^18)) (hq : 120 < p.q) (hn : p.n = 16)
    (hm : p.mBar = 126) (hk : p.tau = 21) :
    budget P 340 ≤ ENNReal.ofReal (12011/10^15) := by
  have ha : ArithmeticAt p.n p.mBar p.tau 185 (10^10) (10^10-185) 3399 41630000000 := by
    rw [hn,hm,hk]
    exact short_arithmetic
  refine cap_product (risk_bound (t := 16/10^18) (s₀ := (3399:ℝ)/10)
    (L := 10^10) (l := 10^10-185) (k := 185) ht hq ?_ ?_ (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (numeric_at (p := p) (by decide) ha) TrapLaw.marginal) (by norm_num)
  · norm_num [hn]
  · norm_num [whiteLoss,rawCap,hf,LDL.ulp,hn,hm,hk]

theorem small_admission : budget smallProfile 340 ≤ ENNReal.ofReal (12011/10^15) :=
  short_admission rfl small_table_bound (by decide +kernel) rfl rfl rfl

theorem noisy_admission : budget noisyProfile 340 ≤ ENNReal.ofReal (12011/10^15) :=
  short_admission rfl noisy_table_bound (by decide +kernel) rfl rfl rfl

theorem calendar_admission : budget calendarProfile 21000 ≤ ENNReal.ofReal (43906/10^19) := by
  have hf : bits calendarProfile = 64 := rfl
  refine cap_product (risk_bound (t := 29/10^12) (s₀ := (209999:ℝ)/10)
    (L := 10^10) (l := 10^10-325) (k := 325) calendar_table_bound
    (by decide +kernel) ?_ ?_ (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num)
    (numeric_at (p := calendar) (by decide) long_arithmetic) TrapLaw.marginal) (by norm_num)
  · norm_num [calendar]
  · norm_num [whiteLoss,rawCap,hf,LDL.ulp,calendar]

#print axioms small_admission
#print axioms noisy_admission
#print axioms calendar_admission
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

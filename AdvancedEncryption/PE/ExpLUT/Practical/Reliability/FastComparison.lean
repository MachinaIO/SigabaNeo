import PE.ExpLUT.Practical.Reliability.FastProfiles
import PE.ExpLUT.Practical.Reliability.JointTV

/-! Adaptive and full joint comparison under the actual finite Setup law. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open SpectralSampler Correctness AnchorTail


namespace RadixTwo
variable [NeZero p.q]

def Target (q : Sampler p) (P : Profile p) (bits : ℕ) :=
  ∀ select : Select p, CloseTo (sampled q select 1)
    (sampled (reference P) select 1) (ENNReal.ofReal (1/2^bits))

structure Rates (d : ℕ) (P : Profile p) (D : Tables p)
    (s e a price : ℝ) (bits : ℕ) : Prop where
  ht : p.sigmaT = trapdoorStdDev
  hn : p.mBar*p.tau*p.n ≤ 265*30*32768
  within : ∀ I : Input p, Source.Admitted P I.T s →
    CloseTo (sampler d P D I) (reference P I) (ENNReal.ofReal e)
  reliable : ∀ T, Source.Admitted P T s → ReliableAt (sampler d P D) T (1/72)
  event : budget P s ≤ ENNReal.ofReal a
  a0 : 0 ≤ a
  e0 : 0 ≤ e
  single : a + e ≤ 1/2^bits
  total : a + p.W * multiplier e ≤ price

variable {P : Profile p} {D : Tables p} {s e a price : ℝ} {d bits : ℕ}

theorem Rates.target (h : Rates d P D s e a price bits) :
    Target (sampler d P D) P bits := by
  intro select
  apply (adaptive_with h.ht h.hn h.within select 1).mono
  rw [Nat.cast_one,one_mul]
  exact plus le_rfl h.event h.a0 h.e0 h.single

/-- The same extension law is used on both sides, including abort.
The retry cost is uniform in the number of column attempts. -/
theorem Rates.compared (h : Rates d P D s e a price bits)
    (H : Fits p) (kind : Extension.Profile) (extra r : ℕ) :
    Compared H (core d P D r H kind extra) P (extLaw p kind extra) (some r) price := by
  intro F x b
  refine (issuance H (body d P D r H kind extra) F x b P s _
    (p.W * ENNReal.ofReal (multiplier e)) h.ht h.hn ?_).mono ?_
  · intro K T ha
    rw [exact_law]
    exact all_columns T (fun left u => accept_tv h.e0 (h.within ⟨left,T,u⟩ ha)
      (h.reliable T ha left u) r) _ F K
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    have := h.e0
    exact plus le_rfl h.event h.a0 (by unfold multiplier; positivity) h.total

local instance : NeZero small.q := ⟨small_fits.hq.ne'⟩

theorem small_rates :
    Rates 3 smallProfile (generated smallProfile factors smallInitialized)
      340 (85/10^13) (12011/10^15) (465/10^13) 35 := by
  refine ⟨rfl, by decide, FastTransform.small_integer_column, ?_, small_admission,
    by norm_num, by norm_num, by norm_num, ?_⟩
  · intro T h a u
    exact (small_columns T h a u).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  · rw [show small.W = 4 from rfl]
    norm_num [multiplier]

theorem small_target :
    Target (sampler 3 smallProfile (generated smallProfile factors smallInitialized))
      smallProfile 35 :=
  small_rates.target

theorem small_compared (r : ℕ) :
    Compared small_fits (smallProtocol r) smallProfile
      (extLaw small Extension.short 4) (some r) (465/10^13) :=
  small_rates.compared small_fits Extension.short 4 r

local instance : NeZero smallNoisy.q := ⟨noisy_fits.hq.ne'⟩

theorem noisy_rates :
    Rates 3 noisyProfile (generated noisyProfile factors noisyInitialized)
      340 (85/10^13) (12011/10^15) (465/10^13) 35 := by
  refine ⟨rfl, by decide, FastTransform.noisy_integer_column, ?_, noisy_admission,
    by norm_num, by norm_num, by norm_num, ?_⟩
  · intro T h a u
    exact (noisy_columns T h a u).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  · rw [show smallNoisy.W = 4 from rfl]
    norm_num [multiplier]

theorem noisy_target :
    Target (sampler 3 noisyProfile (generated noisyProfile factors noisyInitialized))
      noisyProfile 35 :=
  noisy_rates.target

theorem noisy_compared (r : ℕ) :
    Compared noisy_fits (noisyProtocol r) noisyProfile
      (extLaw smallNoisy Extension.short 4) (some r) (465/10^13) :=
  noisy_rates.compared noisy_fits Extension.short 4 r

local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

theorem calendar_rates :
    Rates 14 calendarProfile (generated calendarProfile factors calendarInitialized)
      21000 (117/10^9) (43906/10^19) (304/10^7) 23 := by
  refine ⟨rfl, by decide, FastTransform.calendar_integer_column, ?_, calendar_admission,
    by norm_num, by norm_num, by norm_num, ?_⟩
  · exact calendar_columns
  · rw [show calendar.W = 256 from rfl]
    norm_num [multiplier]

theorem calendar_target :
    Target (sampler 14 calendarProfile (generated calendarProfile factors calendarInitialized))
      calendarProfile 23 :=
  calendar_rates.target

theorem calendar_compared (r : ℕ) :
    Compared calendar_fits (calendarProtocol r) calendarProfile
      (extLaw calendar Extension.long 4) (some r) (304/10^7) :=
  calendar_rates.compared calendar_fits Extension.long 4 r

#print axioms small_target
#print axioms noisy_target
#print axioms calendar_target
#print axioms small_compared
#print axioms noisy_compared
#print axioms calendar_compared

end RadixTwo
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

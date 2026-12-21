import PE.ExpLUT.Practical.Reliability.Joint
import PE.ExpLUT.Practical.StrictChecks

/-! Cutoff control for all original and indexed key schedules under a single
condition on the original centered trapdoor. No numerical hypotheses on
LDL outputs, digit normalizers or seed centers are left in these estimates. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open Correctness SpectralSampler ConcreteTV AnchorTail Stability Extension

variable (H : Fits p) (P : SpectralSampler.Profile p) (D : Tables p)
  (F : FinitePE.BP p) (K : PK p) (T : Trap p)

/-- Reserve slack for Setup and Enc in the 128-bit budget. -/
def allowance := ENNReal.ofReal ((7/10) / 2^128)

theorem retried_bound [NeZero p.q] {a : Extension.Profile} (hm : Matches p a)
    (hw : p.W ≤ 256) {r : ℕ} (hr : 23 ≤ r)
    {δ : ℝ} (hδ : δ ≤ 1/72) (h : Reliable T P D δ) :
    keyRisk (retried H P D a r) F K T ≤ allowance := by
  refine (ColumnRetry.failure H P D r F K T hm h).trans ?_
  have hW : (p.W : ℝ≥0∞) ≤ ENNReal.ofReal 256 := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hw)
  refine le_trans (add_le_add le_rfl (mul_le_mul' hW
    (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal hδ) r))) ?_
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/72) (by norm_num) hr)
    (by norm_num))).trans (by norm_num)

theorem original_lower {a : Extension.Profile} (hm : Matches p a) :
    ENNReal.ofReal (risk a (slots p) 1) ≤ keyRisk (original H P FinitePE.factors D) F K T := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  change _ ≤ ((fair (FinitePE.keyBits p)).map (keyGen H P FinitePE.factors D F K T)) none
  rw [← Extension.original_law H P D F K T hm]
  apply le_trans (ENNReal.ofReal_le_ofReal
    ((stage_law _ _ (Extension.encode p) (slots p) (gap p)
      (Extension.finish H P D F K T) a hm.known).2.1 0))
  exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).le

theorem original_bound [NeZero p.q] {a : Extension.Profile} (hm : Matches p a)
    {δ : ℝ} (h : Reliable T P D δ) :
    keyRisk (original H P FinitePE.factors D) F K T ≤
      ENNReal.ofReal ((slots p : ℝ) * (1/6500000000)) + p.W * ENNReal.ofReal δ := by
  change ((fair (FinitePE.keyBits p)).map (keyGen H P FinitePE.factors D F K T)) none ≤ _
  rw [← Extension.original_law H P D F K T hm]
  refine (stage_upper a (Extension.encode p) (slots p) (gap p) (Extension.finish H P D F K T)
    indexed_law 0 ((p.W:ℝ≥0∞) * ENNReal.ofReal δ) ?_).trans (add_le_add ?_ le_rfl)
  · intro u hu
    rw [finish_event H P D F K T u (reachable hm u hu)]
    exact column_union _ _ (fun _ => h _ _)
  · rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [((word_law _ (Extension.encode p)).1 a hm.known).2.1, risk, pow_one]
    have ha := (risk_bounds.2 a hm.known).2.1
    have hi := one_add_mul_le_pow (show -2 ≤ -(miss a 128) by linarith) (slots p)
    rw [← sub_eq_add_neg] at hi
    linarith only [hi, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (slots p))]

theorem tiny [NeZero p.q] {a : Extension.Profile} (hm : Matches p a)
    (hn : slots p = 10144) (hw : p.W = 4) (h : Reliable T P D (1/290000)) :
    keyRisk (original H P FinitePE.factors D) F K T ≤ ENNReal.ofReal (1/64000) := by
  refine (original_bound H P D F K T hm h).trans ?_
  rw [hn, hw, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem extension_only [NeZero p.q] {a : Extension.Profile} (hm : Matches p a)
    (hw : p.W = 256) (h : Reliable T P D (1/72)) :
    keyRisk (Correctness.indexed H P D a 4) F K T ≤ ENNReal.ofReal (39/40) := by
  refine (AnchorTail.key_failure H P D K T F hm (by norm_num) (by norm_num) h).trans ?_
  rw [hw, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

local instance : NeZero small.q := ⟨small_fits.hq.ne'⟩

theorem small_columns (T : Trap small) (h : Source.Admitted smallProfile T 340) :
    Reliable T smallProfile (generated smallProfile FinitePE.factors smallInitialized) (1/290000) := by
  refine ColumnRetry.margin_reliable T _ _ small_sizes
    (Source.small_source_conditions ⟨0,T,0⟩ h).2.1 (by decide +kernel) small_density
    (t := 203/10^13) ?_ (fun a v => Source.small_source_column ⟨a,T,v⟩ h)
  rw [AnchorTail.charge, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Params.mB, small]

local instance : NeZero smallNoisy.q := ⟨noisy_fits.hq.ne'⟩

theorem noisy_columns (T : Trap smallNoisy) (h : Source.Admitted noisyProfile T 340) :
    Reliable T noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized) (1/290000) := by
  refine ColumnRetry.margin_reliable T _ _ noisy_sizes
    (Source.noisy_source_conditions ⟨0,T,0⟩ h).2.1 (by decide +kernel) noisy_density
    (t := 203/10^13) ?_ (fun a v => Source.noisy_source_column ⟨a,T,v⟩ h)
  rw [AnchorTail.charge, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Params.mB, smallNoisy, small]

local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

theorem calendar_columns (T : Trap calendar) (h : Source.Admitted calendarProfile T 21000) :
    Reliable T calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized) (1/72) := by
  refine ColumnRetry.margin_reliable T _ _ calendar_sizes
    (Source.calendar_source_conditions ⟨0,T,0⟩ h).2.1 (by decide +kernel) calendar_density
    (t := 1/2^23) ?_ (fun a v => Source.Strict.calendar_column ⟨a,T,v⟩ h)
  rw [AnchorTail.charge, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Params.mB, calendar]

#print axioms retried_bound
#print axioms original_lower
#print axioms original_bound
#print axioms small_columns
#print axioms noisy_columns
#print axioms calendar_columns
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

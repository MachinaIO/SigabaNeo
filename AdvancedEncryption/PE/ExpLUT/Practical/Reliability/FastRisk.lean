import PE.ExpLUT.Practical.Reliability.FastLaw
import PE.ExpLUT.Practical.Reliability.Columns

/-! Whole-column retry failure for radix-two generation with the signed inclusive cutoff. -/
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
open ConcreteTV Stability Extension
open ColumnRetry (region accepted_failure)
variable [NeZero p.q]

def ReliableAt (q : Sampler p) (T : Trap p) (δ : ℝ) : Prop :=
  ∀ a u, (q ⟨a,T,u⟩).toOuterMeasure (badColumn p) ≤ ENNReal.ofReal δ

theorem reliable (T : Trap p) (P : SpectralSampler.Profile p) (q : Sampler p)
    {N : ℕ} (sz : Sizes P N) (hd : Stability.Domain ⟨0,T,0⟩ P)
    (hn : p.tau * p.n ≤ 2^24)
    (hg : ∀ I : Input p, GadgetDensity I P (Gadget.uniformMass p))
    {δ t : ℝ} (h : AnchorTail.charge p + ENNReal.ofReal t ≤ ENNReal.ofReal δ)
    (htv : ∀ a v, CloseTo (q ⟨a,T,v⟩)
      ((ideal ⟨a,T,v⟩ P.ok).map some) (ENNReal.ofReal t)) : ReliableAt q T δ := by
  intro a v
  let I : Input p := ⟨a,T,v⟩
  have hb := Convolution.variance_pos (Convolution.sigma_pos P)
  have hp := Convolution.variance_pos P.gadgetPos
  have hq := Convolution.comparison I P (by rw [← Convolution.cov_eq]; exact margin_pos hb hd)
    (margin_wide hb hp sz.gadget hd) hn
  have hf := flat_of_convolution I (Convolution.projected P)
    (u := Gadget.uniformMass p) ⟨(hg I).lower, (hg I).upper⟩ hq
  exact ((htv a v _).trans (add_le_add_left (ideal_failure I P.ok hf) _)).trans h

theorem failure (d : ℕ) (H : Fits p) (P : SpectralSampler.Profile p) (D : Tables p) (r : ℕ)
    (F : FinitePE.BP p) (K : PK p) (T : Trap p) {a : Extension.Profile} (hm : Matches p a)
    {δ : ℝ} (h : ReliableAt (sampler d P D) T δ) :
    keyRisk (body d P D r H a 4) F K T ≤
      ENNReal.ofReal (22911254528 * (1/6500000000)^5) + p.W * (ENNReal.ofReal δ)^r := by
  refine (stage_upper a (Extension.encode p) (slots p) (region p r) (collect d P D r F K T)
    indexed_law 4 ((p.W : ℝ≥0∞) * ENNReal.ofReal δ ^ r) ?_).trans (add_le_add ?_ le_rfl)
  · intro u hu
    change ((fair _).map (collect d P D r F K T u)) none ≤ _
    rw [collect_abort d P D r F K T H u (reachable hm u hu)]
    apply column_union
    intro t
    rw [accepted_failure]
    exact pow_le_pow_left₀ bot_le (h _ _) _
  · rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [((word_law _ (Extension.encode p)).1 a hm.known).2.1, risk]
    obtain ⟨hm0,hm1⟩ := (risk_bounds.2 a hm.known).1 128
    have hs := (risk_bounds.2 a hm.known).2.1
    have hx := pow_le_one₀ hm0 hm1 (n := 5)
    have hy := pow_nonneg hm0 5
    have hb := one_add_mul_le_pow (show -2 ≤ -(miss a 128^5) by linarith) (slots p)
    rw [← sub_eq_add_neg] at hb
    have hn : (slots p:ℝ) ≤ 22911254528 := by exact_mod_cast hm.size
    have hp := mul_le_mul hn (pow_le_pow_left₀ hm0 hs 5) hy (by norm_num)
    change 1 - (1 - miss a 128 ^ 5) ^ slots p ≤ _
    linarith

theorem retried_bound (d : ℕ) (H : Fits p) (P : SpectralSampler.Profile p) (D : Tables p)
    (F : FinitePE.BP p) (K : PK p) (T : Trap p) {a : Extension.Profile} (hm : Matches p a)
    (hw : p.W ≤ 256) {r : ℕ} (hr : 23 ≤ r)
    {δ : ℝ} (hδ : δ ≤ 1/72) (h : ReliableAt (sampler d P D) T δ) :
    keyRisk (body d P D r H a 4) F K T ≤ allowance := by
  refine (failure d H P D r F K T hm h).trans ?_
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

local instance : NeZero small.q := ⟨small_fits.hq.ne'⟩

theorem small_columns (T : Trap small) (h : Source.Admitted smallProfile T 340) :
    ReliableAt (sampler 3 smallProfile (generated smallProfile FinitePE.factors smallInitialized)) T (1/290000) := by
  refine reliable T _ _ small_sizes
    (Source.small_source_conditions ⟨0,T,0⟩ h).2.1 (by decide +kernel) small_density
    (t := 85/10^13) ?_ (fun a v => FastTransform.small_integer_column ⟨a,T,v⟩ h)
  rw [AnchorTail.charge, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Params.mB, small]

local instance : NeZero smallNoisy.q := ⟨noisy_fits.hq.ne'⟩

theorem noisy_columns (T : Trap smallNoisy) (h : Source.Admitted noisyProfile T 340) :
    ReliableAt (sampler 3 noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized)) T (1/290000) := by
  refine reliable T _ _ noisy_sizes
    (Source.noisy_source_conditions ⟨0,T,0⟩ h).2.1 (by decide +kernel) noisy_density
    (t := 85/10^13) ?_ (fun a v => FastTransform.noisy_integer_column ⟨a,T,v⟩ h)
  rw [AnchorTail.charge, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Params.mB, smallNoisy, small]

local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

theorem calendar_columns (T : Trap calendar) (h : Source.Admitted calendarProfile T 21000) :
    ReliableAt (sampler 14 calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized)) T (1/72) := by
  refine reliable T _ _ calendar_sizes
    (Source.calendar_source_conditions ⟨0,T,0⟩ h).2.1 (by decide +kernel) calendar_density
    (t := 117/10^9) ?_ (fun a v => FastTransform.calendar_integer_column ⟨a,T,v⟩ h)
  rw [AnchorTail.charge, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Params.mB, calendar]


#print axioms retried_bound
#print axioms small_columns
#print axioms noisy_columns
#print axioms calendar_columns

end RadixTwo
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

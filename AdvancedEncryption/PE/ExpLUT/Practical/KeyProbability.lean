import PE.ExpLUT.Practical.ConditionalTail

/-! Exact product of successful anchor probabilities and bounds for the
finite KeyGen tape. The trapdoor assumptions are shared across all
syndromes and are separated from the extension and table budgets. -/
namespace AdvancedEncryption.ExpLUT.Practical.AnchorTail
open Cslib Cslib.Probability Compact PreimageSampling BlockSampler FinitePE
open SpectralSampler ConcreteTV Extension
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

section Product
variable {α ι : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

omit [Fintype α] in
theorem complement (q : PMF α) (E : Set α) :
    q.toOuterMeasure E + q.toOuterMeasure Eᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  refine Eq.trans (tsum_congr ?_) q.tsum_coe
  intro a
  by_cases ha : a ∈ E <;> simp [ha]

theorem all_success (q : ι → PMF α) (E : Set α) :
    (PMF.pi q).toOuterMeasure {x | ∃ i, x i ∈ E} +
      ∏ i, (1 - (q i).toOuterMeasure E) = 1 := by
  have hi (i : ι) : 1 - (q i).toOuterMeasure E =
      ∑ a, Eᶜ.indicator (⇑(q i)) a := by
    rw [← complement (q i) E, ENNReal.add_sub_cancel_left (PMF.toOuterMeasure_ne_top _ _),
      PMF.toOuterMeasure_apply, tsum_fintype]
  simp_rw [hi]
  rw [Fintype.prod_sum]
  refine Eq.trans ?_ (complement (PMF.pi q) {x | ∃ i, x i ∈ E})
  congr 1
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∃ i, x i ∈ E
  · obtain ⟨i, hi⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (Set.indicator_of_notMem (show x i ∉ Eᶜ by simp [hi]) (⇑(q i)))]
    exact (Set.indicator_of_notMem (show x ∉ {x | ∃ i, x i ∈ E}ᶜ
      from fun hn => hn ⟨i,hi⟩) _).symm
  · rw [Set.indicator_of_mem (show x ∈ {x | ∃ i, x i ∈ E}ᶜ from hx), PMF.pi_apply]
    exact Finset.prod_congr rfl fun i _ =>
      Set.indicator_of_mem (show x i ∈ Eᶜ from fun h => hx ⟨i,h⟩) _

theorem any_failure (q : ι → PMF α) (E : Set α) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (h : ∀ i, (q i).toOuterMeasure E ≤ ENNReal.ofReal δ) :
    (PMF.pi q).toOuterMeasure {x | ∃ i, x i ∈ E} ≤
      ENNReal.ofReal (1 - (1-δ)^Fintype.card ι) := by
  rw [ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr h1) _), ENNReal.ofReal_one]
  apply ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top
  rw [add_comm]
  refine le_trans ?_ (all_success q E).le
  apply add_le_add_right
  rw [ENNReal.ofReal_pow (sub_nonneg.mpr h1), ENNReal.ofReal_sub _ hδ, ENNReal.ofReal_one]
  have hl := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => tsub_le_tsub_left (h i) 1)
  simpa only [Finset.prod_const, Finset.card_univ] using hl
end Product

variable {p : Params} [NeZero p.q]

/-- The untruncated computation reads only the trapdoor. -/
def Stable (T : Trap p) (P : SpectralSampler.Profile p) : Prop :=
  CloseTo (untruncated (scheme ⟨0,T,0⟩ P))
    (Convolution.reference P.gadgetStd T) (ENNReal.ofReal ε)

theorem stable_at (I : Input p) (P : SpectralSampler.Profile p) (h : Stable I.T P) :
    CloseTo (untruncated (scheme I P))
      (Convolution.reference P.gadgetStd I.T) (ENNReal.ofReal ε) := h

/-- A single trapdoor and arbitrary public, extension and syndrome values. -/
def Reliable (T : Trap p) (P : SpectralSampler.Profile p) (D : Tables p) (δ : ℝ) : Prop :=
  ∀ a u, (output (p := p) ⟨a,T,u⟩ P D).toOuterMeasure (badColumn p) ≤ ENNReal.ofReal δ

theorem reliable_of_bounds (T : Trap p) (P : SpectralSampler.Profile p) (D : Tables p)
    {δ : ℝ} (h : charge p + ENNReal.ofReal (bound p) ≤ ENNReal.ofReal δ)
    (hd : ∀ I : Input p, GadgetDensity I P (Gadget.uniformMass p))
    (hc : ∀ I : Input p, I.T = T → ∀ x, convolution I.T (Convolution.reference P.gadgetStd I.T)
      (gadgetBase (scheme I P)) x ∈ Set.Icc (ENNReal.ofReal (1-ε) * targetBase p x)
        (densityUpper * targetBase p x))
    (htv : ∀ I : Input p, I.T = T → CloseTo (FiniteSampler.column I P D).law
      ((ideal I P.ok).map some) (ENNReal.ofReal (bound p))) :
    Reliable T P D δ := by
  intro a u
  let I : Input p := ⟨a,T,u⟩
  have hd' : GadgetDensity I (Convolution.projected P) (Gadget.uniformMass p) :=
    ⟨(hd I).lower, (hd I).upper⟩
  have hf := flat_of_convolution I _ hd' (hc I rfl)
  exact (output_failure I P D hf (htv I rfl)).trans h

theorem key_failure (H : Fits p) (P : SpectralSampler.Profile p) (D : Tables p)
    (K : PK p) (T : Trap p) (F : BP p) {a : Extension.Profile} (hm : Matches p a)
    {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (h : Reliable T P D δ) :
    law H P D F K T a 4 none ≤ ENNReal.ofReal (1/2^128) + ENNReal.ofReal (1 - (1-δ)^p.W) := by
  refine five_abort H P D F K T hm _ fun v hv => ?_
  rw [finish_event H P D F K T v hv]
  conv_rhs => rw [← Fintype.card_fin p.W]
  apply any_failure _ _ hδ h1
  intro i
  exact h _ _

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_reliable (T : Trap small) (hd : Convolution.Domain T smallProfile)
    (hs : Stable T smallProfile) :
    Reliable T smallProfile (generated smallProfile FinitePE.factors smallInitialized) (1/290000) := by
  refine reliable_of_bounds T smallProfile (generated smallProfile FinitePE.factors smallInitialized) ?_
    small_density
    (fun I h => Convolution.small_convolution I (h.symm ▸ hd)) ?_
  · rw [charge, ← ENNReal.ofReal_add (by positivity) (by unfold bound calls ε; positivity)]
    apply ENNReal.ofReal_le_ofReal
    norm_num [bound, calls, ε, Params.mB, small]
  · intro I h
    subst T
    exact column_comparison I smallProfile smallInitialized small_widths small_surrogate
      (small_finiteChecks I) (Convolution.reference smallProfile.gadgetStd I.T)
      (Convolution.small_analytic I hd (stable_at I _ hs))

theorem small_key_failure (K : PK small) (T : Trap small) (F : BP small)
    (hd : Convolution.Domain T smallProfile) (hs : Stable T smallProfile) :
    law small_fits smallProfile (generated smallProfile FinitePE.factors smallInitialized)
      F K T short 4 none ≤ ENNReal.ofReal (1/72000) := by
  refine (key_failure small_fits smallProfile (generated smallProfile FinitePE.factors smallInitialized)
    K T F small_matches (by norm_num : (0:ℝ) ≤ 1/290000)
    (by norm_num) (small_reliable T hd hs)).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num [small])]
  exact ENNReal.ofReal_le_ofReal (by norm_num [small])

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_reliable (T : Trap smallNoisy) (hd : Convolution.Domain T noisyProfile)
    (hs : Stable T noisyProfile) :
    Reliable T noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized) (1/290000) := by
  refine reliable_of_bounds T noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized) ?_
    noisy_density
    (fun I h => Convolution.noisy_convolution I (h.symm ▸ hd)) ?_
  · rw [charge, ← ENNReal.ofReal_add (by positivity) (by unfold bound calls ε; positivity)]
    apply ENNReal.ofReal_le_ofReal
    norm_num [bound, calls, ε, Params.mB, smallNoisy, small]
  · intro I h
    subst T
    exact column_comparison I noisyProfile noisyInitialized noisy_widths noisy_surrogate
      (noisy_finiteChecks I) (Convolution.reference noisyProfile.gadgetStd I.T)
      (Convolution.noisy_analytic I hd (stable_at I _ hs))

theorem noisy_key_failure (K : PK smallNoisy) (T : Trap smallNoisy) (F : BP smallNoisy)
    (hd : Convolution.Domain T noisyProfile) (hs : Stable T noisyProfile) :
    law noisy_fits noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized)
      F K T short 4 none ≤ ENNReal.ofReal (1/72000) := by
  refine (key_failure noisy_fits noisyProfile (generated noisyProfile FinitePE.factors noisyInitialized)
    K T F noisy_matches (by norm_num : (0:ℝ) ≤ 1/290000)
    (by norm_num) (noisy_reliable T hd hs)).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num [smallNoisy, small])]
  exact ENNReal.ofReal_le_ofReal (by norm_num [smallNoisy, small])

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_reliable (T : Trap calendar) (hd : Convolution.Domain T calendarProfile)
    (hs : Stable T calendarProfile) :
    Reliable T calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized) (1/72) := by
  refine reliable_of_bounds T calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized) ?_
    calendar_density
    (fun I h => Convolution.calendar_convolution I (h.symm ▸ hd)) ?_
  · rw [charge, ← ENNReal.ofReal_add (by positivity) (by unfold bound calls ε; positivity)]
    apply ENNReal.ofReal_le_ofReal
    norm_num [bound, calls, ε, Params.mB, calendar]
  · intro I h
    subst T
    exact column_comparison I calendarProfile calendarInitialized calendar_widths calendar_surrogate
      (calendar_finiteChecks I) (Convolution.reference calendarProfile.gadgetStd I.T)
      (Convolution.calendar_analytic I hd (stable_at I _ hs))

theorem calendar_key_failure (K : PK calendar) (T : Trap calendar) (F : BP calendar)
    (hd : Convolution.Domain T calendarProfile) (hs : Stable T calendarProfile) :
    law calendar_fits calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized)
      F K T long 4 none ≤ ENNReal.ofReal (39/40) := by
  refine (key_failure calendar_fits calendarProfile (generated calendarProfile FinitePE.factors calendarInitialized)
    K T F calendar_matches (by norm_num : (0:ℝ) ≤ 1/72)
    (by norm_num) (calendar_reliable T hd hs)).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num [calendar])]
  exact ENNReal.ofReal_le_ofReal (by norm_num [calendar])

#print axioms all_success
#print axioms key_failure
#print axioms small_key_failure
#print axioms noisy_key_failure
#print axioms calendar_key_failure
end
end AdvancedEncryption.ExpLUT.Practical.AnchorTail

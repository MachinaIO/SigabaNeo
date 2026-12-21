import PE.ExpLUT.Practical.Reliability.Columns

/-! Budgets for all eight concrete cores, including the empty-output mass
on the full authorized transcript. The original calendar protocol has a
strict unconditional lower bound. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open Correctness

variable (H : Fits p) (body : KeyBody p factors)
  (F : FinitePE.BP p) (x : Attr p) (b : Bool)

def budget (P : SpectralSampler.Profile p) (s : ℝ) :=
  TrapLaw.overhead * AdmissionRisk.risk P TrapLaw.symmetric s

/-- Reduce the remaining probability to one symmetric product event
on the trapdoor alone. The moment estimate is in Reliability.Admission. -/
theorem total (P : SpectralSampler.Profile p) (s : ℝ)
    (ht : p.sigmaT = trapdoorStdDev) (hn : p.mBar*p.tau*p.n ≤ 265*30*32768)
    (hs : p.sigmaChi = 0 ∨ p.sigmaChi = chi)
    (margin : Safe p) (auth : F.result x = 0) {δ ε : ℝ≥0∞}
    (k : ∀ K T, Source.Admitted P T s → keyRisk body F K T ≤ δ)
    (bounded : setupLaw p none + (δ + encRisk p) ≤ ε) :
    failed H F x b (protocol H body) ≤ budget P s + ε := by
  refine (failure_bound H body F x b hs margin auth _ _ k).trans ?_
  rw [add_comm (setupLaw p none), add_assoc]
  exact add_le_add (TrapLaw.admission P s ht hn) bounded

set_option exponentiation.threshold 9000 in
theorem compact_budget {a e : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal (1/2^4186)) (he : e ≤ ENNReal.ofReal (1/2^8177)) :
    a + (allowance + e) ≤ ENNReal.ofReal (1/2^128) := by
  refine le_trans (add_le_add ha (add_le_add le_rfl he)) ?_
  rw [allowance, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

set_option exponentiation.threshold 9000 in
theorem noisy_budget :
    setupLaw smallNoisy none + (allowance + encRisk smallNoisy) ≤
      ENNReal.ofReal (5885014698/10^22) := by
  refine le_trans (add_le_add noisy_setup (add_le_add le_rfl
    ((enc_bound smallNoisy).trans (add_le_add (secret_cap noisy_fits) le_rfl)))) ?_
  rw [noisy_loss, noisy_layout.2, allowance, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

set_option exponentiation.threshold 9000 in
theorem baseline_budget {p : Params} (ha : setupLaw p none ≤ ENNReal.ofReal (1/2^4186))
    (he : encRisk p ≤ ENNReal.ofReal (5885014698/10^22)) :
    setupLaw p none + (ENNReal.ofReal (1/64000) + encRisk p) ≤ ENNReal.ofReal (1/63000) := by
  refine le_trans (add_le_add ha (add_le_add le_rfl he)) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

set_option exponentiation.threshold 9000 in
theorem single_budget :
    setupLaw calendar none + (ENNReal.ofReal (39/40) + encRisk calendar) ≤ ENNReal.ofReal (122/125) := by
  refine le_trans (add_le_add calendar_setup (add_le_add le_rfl calendar_enc)) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

open SpectralSampler ConcreteSpectral

theorem core_as_original (P : Profile p) (D : Tables p) :
    FinitePE.core H P factors D = protocol H (original H P factors D) := rfl

theorem core_as_indexed (P : Profile p) (D : Tables p) (a : Extension.Profile) (r : ℕ) :
    Extension.indexedCore H P D a r = protocol H (indexed H P D a r) := rfl

theorem core_as_retried (P : Profile p) (D : Tables p) (a : Extension.Profile) (r : ℕ) :
    ColumnRetry.core H P D r a = protocol H (retried H P D a r) := rfl

local instance : NeZero small.q := ⟨small_fits.hq.ne'⟩
local instance : NeZero smallNoisy.q := ⟨noisy_fits.hq.ne'⟩
local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

set_option exponentiation.threshold 9000 in
theorem small_total (F : FinitePE.BP small) (x : Attr small) (b : Bool) (auth : F.result x = 0) :
    failed small_fits F x b smallPE ≤ budget smallProfile 340 + ENNReal.ofReal (1/63000) ∧
    failed small_fits F x b ColumnRetry.small23 ≤ budget smallProfile 340 + ENNReal.ofReal (1/2^128) := by
  let D := generated smallProfile factors smallInitialized
  constructor
  · refine total small_fits (original small_fits smallProfile factors D) F x b smallProfile 340
      rfl (by decide) (.inl rfl) small_safe auth ?_ (baseline_budget small_setup
        (small_enc.trans (ENNReal.ofReal_le_ofReal (by norm_num))))
    exact fun K T h => tiny small_fits smallProfile D F K T Extension.small_matches
      Extension.small_slots rfl (small_columns T h)
  refine total small_fits (retried small_fits smallProfile D Extension.short 23)
    F x b smallProfile 340 rfl (by decide) (.inl rfl) small_safe auth ?_
    (compact_budget small_setup small_enc)
  exact fun K T h => retried_bound small_fits smallProfile D F K T Extension.small_matches
    (by decide) le_rfl (by norm_num : (1:ℝ)/290000 ≤ 1/72) (small_columns T h)

theorem noisy_total (F : FinitePE.BP smallNoisy) (x : Attr smallNoisy) (b : Bool)
    (auth : F.result x = 0) :
    failed noisy_fits F x b noisyPE ≤ budget noisyProfile 340 + ENNReal.ofReal (1/63000) ∧
    ENNReal.ofReal (5885014697/10^22) ≤ failed noisy_fits F x b ColumnRetry.noisy23 ∧
    failed noisy_fits F x b ColumnRetry.noisy23 ≤
      budget noisyProfile 340 + ENNReal.ofReal (5885014698/10^22) := by
  let D := generated noisyProfile factors noisyInitialized
  let key := retried noisy_fits noisyProfile D Extension.short 23
  refine ⟨?_,noisy_enc.1.trans (enc_floor noisy_fits key F x b (.inr rfl) noisy_safe auth),?_⟩
  · refine total noisy_fits (original noisy_fits noisyProfile factors D) F x b noisyProfile 340
      rfl (by decide) (.inr rfl) noisy_safe auth ?_ (baseline_budget noisy_setup noisy_enc.2)
    exact fun K T h => tiny noisy_fits noisyProfile D F K T Extension.noisy_matches
      Extension.small_slots rfl (noisy_columns T h)
  refine total noisy_fits key F x b noisyProfile 340 rfl (by decide) (.inr rfl) noisy_safe auth
    ?_ noisy_budget
  exact fun K T h => retried_bound noisy_fits noisyProfile D F K T Extension.noisy_matches
    (by decide) le_rfl (by norm_num : (1:ℝ)/290000 ≤ 1/72) (noisy_columns T h)

theorem calendar_baseline (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)
    (auth : F.result x = 0) :
    ENNReal.ofReal (1/2) < failed calendar_fits F x b calendarPE := by
  let D := generated calendarProfile factors calendarInitialized
  let a := Extension.risk Extension.long 22911254528 1
  have ha : ENNReal.ofReal (1/2) < ENNReal.ofReal a :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) Extension.risk_bounds.1)).mpr
      Extension.risk_bounds.1
  rw [calendarPE,core_as_original]
  refine ha.trans_le (key_floor calendar_fits (original calendar_fits calendarProfile factors D)
    F x b (.inr rfl) calendar_safe auth (ENNReal.ofReal a) ?_ ?_)
  · have h : a ≤ 1 := by
      have h₁ := ((Extension.risk_bounds.2 Extension.long (Or.inr rfl)).1 128).2
      rw [show a = Extension.risk Extension.long 22911254528 1 from rfl,Extension.risk,pow_one]
      exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr h₁) _)
    exact (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one
  · intro K T
    have h := original_lower calendar_fits calendarProfile D F K T Extension.calendar_matches
    rw [Extension.slots, Extension.calendar_slots] at h
    exact h

theorem calendar_retried (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)
    (auth : F.result x = 0) (r : ℕ) (hr : 23 ≤ r) :
    failed calendar_fits F x b (ColumnRetry.core calendar_fits calendarProfile
      (generated calendarProfile factors calendarInitialized) r Extension.long) ≤
      budget calendarProfile 21000 + ENNReal.ofReal (1/2^128) := by
  let D := generated calendarProfile factors calendarInitialized
  rw [core_as_retried]
  refine total calendar_fits (retried calendar_fits calendarProfile D Extension.long r)
    F x b calendarProfile 21000 rfl (by decide) (.inr rfl) calendar_safe auth ?_
    (compact_budget calendar_setup calendar_enc)
  exact fun K T h => retried_bound calendar_fits calendarProfile D F K T Extension.calendar_matches
    (by decide) hr le_rfl (calendar_columns T h)

theorem calendar_total (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)
    (auth : F.result x = 0) :
    ENNReal.ofReal (1/2) < failed calendar_fits F x b calendarPE ∧
    failed calendar_fits F x b Extension.calendarFivePE ≤
      budget calendarProfile 21000 + ENNReal.ofReal (122/125) ∧
    failed calendar_fits F x b ColumnRetry.calendar23 ≤
      budget calendarProfile 21000 + ENNReal.ofReal (1/2^128) ∧
    failed calendar_fits F x b ColumnRetry.calendar64 ≤
      budget calendarProfile 21000 + ENNReal.ofReal (1/2^128) := by
  let D := generated calendarProfile factors calendarInitialized
  refine ⟨calendar_baseline F x b auth, ?_, calendar_retried F x b auth 23 le_rfl,
    calendar_retried F x b auth 64 (by decide)⟩
  rw [Extension.calendarFivePE, core_as_indexed]
  refine total calendar_fits (Correctness.indexed calendar_fits calendarProfile D Extension.long 4)
    F x b calendarProfile 21000 rfl (by decide) (.inr rfl) calendar_safe auth ?_ single_budget
  exact fun K T h => extension_only calendar_fits calendarProfile D F K T Extension.calendar_matches
    rfl (calendar_columns T h)

theorem compiled_failure (C : Core p) (G : Gates C) (ok : Executes H G.machines) :
    chance (G.machines.joint (wiring H F x b)) (fun y => y.2.2.2 ≠ [b]) =
      failed H F x b C := by
  rw [(ok F x b).1]
  rfl

#print axioms small_total
#print axioms noisy_total
#print axioms calendar_total
#print axioms calendar_retried
#print axioms compiled_failure
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

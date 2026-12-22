import PE.ExpLUT.Practical.Reliability.Closed

/-! Statistical distance to ideal coset sampling with the actual Setup distribution. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open SpectralSampler ConcreteTV ConcreteSpectral Stability

/-- The comparison samples a fresh array of independent fair words for every
call. A failed column is an observable output, also when the caller keeps
the trapdoor and all public setup data. -/
abbrev Sampler (p : Params) := Input p → PMF (Option (Column p))

def concrete (P : Profile p) (D : Tables p) : Sampler p :=
  fun I => (FiniteSampler.column I P D).law

variable [NeZero p.q]

def reference (P : Profile p) : Sampler p :=
  fun I => (ideal I P.ok).map some

def Within (P : Profile p) (D : Tables p) (cap fee : ℝ) :=
  ∀ I : Input p, Source.Admitted P I.T cap →
    CloseTo (concrete P D I) (reference P I) (ENNReal.ofReal fee)

def shortFee : ℝ := 678/10^14
def longFee : ℝ := 1136/10^10

local instance : NeZero small.q := ⟨small_fits.hq.ne'⟩

theorem small_within :
    Within smallProfile (generated smallProfile factors smallInitialized) 340 shortFee := by
  intro I ha
  have h := Source.Strict.column_with_fee
    (fee := Source.avgCost (427/10^14) (1614/10^15)) (by norm_num [Source.avgCost])
    I _ small_sizes (Source.small_source_conditions I ha).2.1 (Source.small_average I ha)
    rfl small_gpv_width (by decide +kernel) small_surrogate _
    (Source.Strict.draw_bounds I _ smallInitialized small_surrogate small_gaussians small_checks)
  exact h.mono (ENNReal.ofReal_le_ofReal (by
    norm_num [Source.Strict.columnCost,calls,Source.avgCost,ε,Params.mB,small,shortFee]))

local instance : NeZero smallNoisy.q := ⟨noisy_fits.hq.ne'⟩

theorem noisy_within :
    Within noisyProfile (generated noisyProfile factors noisyInitialized) 340 shortFee := by
  intro I ha
  have h := Source.Strict.column_with_fee
    (fee := Source.avgCost (427/10^14) (1614/10^15)) (by norm_num [Source.avgCost])
    I _ noisy_sizes (Source.noisy_source_conditions I ha).2.1 (Source.noisy_average I ha)
    rfl noisy_gpv_width (by decide +kernel) noisy_surrogate _
    (Source.Strict.draw_bounds I _ noisyInitialized noisy_surrogate noisy_gaussians noisy_checks)
  exact h.mono (ENNReal.ofReal_le_ofReal (by
    norm_num [Source.Strict.columnCost,calls,Source.avgCost,ε,Params.mB,smallNoisy,small,shortFee]))

local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

theorem calendar_within :
    Within calendarProfile (generated calendarProfile factors calendarInitialized) 21000 longFee := by
  intro I ha
  exact (Source.Strict.calendar_charge I ha).mono (ENNReal.ofReal_le_ofReal (by
    norm_num [Source.Strict.columnCost,calls,Source.avgCost,ε,Params.mB,calendar,longFee]))

omit [NeZero p.q] in
/-- A transformation of the joint distribution after Setup. A shared bad
trapdoor is charged once, even if many subsequent draws depend on it. -/
theorem setup_mix {α : Type} (P : Profile p) (cap : ℝ)
    (ht : p.sigmaT = trapdoorStdDev) (hn : p.mBar*p.tau*p.n ≤ 265*30*32768)
    {f g : Option (PK p × Trap p) → PMF α} {δ : ℝ≥0∞} (hnone : f none = g none)
    (h : ∀ K T, Source.Admitted P T cap → CloseTo (f (some (K,T))) (g (some (K,T))) δ) :
    CloseTo ((setupLaw p).bind f) ((setupLaw p).bind g) (budget P cap + δ) := by
  let bad : Set (Option (PK p × Trap p)) :=
    {A | ∃ K T, A = some (K,T) ∧ ¬Source.Admitted P T cap}
  intro E
  have point : ∀ y, (f y).toOuterMeasure E ≤
      (g y).toOuterMeasure E + (bad.indicator (fun _ => (1 : ℝ≥0∞)) y + δ) := by
    rintro (_|⟨K,T⟩)
    · rw [hnone]
      exact le_add_right le_rfl
    by_cases ha : Source.Admitted P T cap
    · exact (h K T ha E).trans (add_le_add le_rfl (le_add_left le_rfl))
    · rw [Set.indicator_of_mem (show some (K,T) ∈ bad from ⟨K,T,rfl,ha⟩)]
      exact (chance_le (f _) (fun x => x ∈ E)).trans (le_add_left (le_add_right le_rfl))
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
  apply (avg_mono (setupLaw p) point).trans
  rw [avg_add,avg_add,avg_indicator,avg_const]
  exact add_le_add le_rfl (add_le_add (TrapLaw.admission P cap ht hn) le_rfl)

/-- The caller can choose each row and syndrome after observing the
master key, including the trapdoor, and all previous results. -/
abbrev Select (p : Params) :=
  PK p → Trap p → List (Option (Column p)) → Left p × R p

def series (q : Sampler p) (select : Select p) (K : PK p) (T : Trap p) :
    ℕ → List (Option (Column p)) → PMF (List (Option (Column p)))
  | 0, xs => PMF.pure xs
  | n+1, xs =>
    let input := select K T xs
    (q ⟨input.1,T,input.2⟩).bind fun z => series q select K T n (z :: xs)

def sampled (q : Sampler p) (select : Select p) (n : ℕ) :=
  (setupLaw p).bind fun
    | none => PMF.pure none
    | some (K,T) => (series q select K T n []).map fun xs => some ((K,T),xs)

theorem adaptive_with {P : Profile p} {q : Sampler p} {cap fee : ℝ}
    (ht : p.sigmaT = trapdoorStdDev) (hn : p.mBar*p.tau*p.n ≤ 265*30*32768)
    (h : ∀ I : Input p, Source.Admitted P I.T cap →
      CloseTo (q I) (reference P I) (ENNReal.ofReal fee)) (select : Select p) (n : ℕ) :
    CloseTo (sampled q select n) (sampled (reference P) select n)
      (budget P cap + n * ENNReal.ofReal fee) := by
  unfold sampled
  refine setup_mix P cap ht hn ?_ ?_
  · rfl
  intro K T ha
  have hs (xs : List (Option (Column p))) :
      CloseTo (series q select K T n xs) (series (reference P) select K T n xs)
        (n * ENNReal.ofReal fee) := by
    induction n generalizing xs with
    | zero => rw [Nat.cast_zero,zero_mul,series,series]; exact CloseTo.refl _
    | succ n ih =>
      rw [series,series,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (h ⟨(select K T xs).1,T,(select K T xs).2⟩ ha).bind (fun z _ => ih (z::xs))
  exact (hs []).map _

theorem adaptive {P : Profile p} {D : Tables p} {cap fee : ℝ}
    (ht : p.sigmaT = trapdoorStdDev) (hn : p.mBar*p.tau*p.n ≤ 265*30*32768)
    (h : Within P D cap fee) (select : Select p) (n : ℕ) :
    CloseTo (sampled (concrete P D) select n) (sampled (reference P) select n)
      (budget P cap + n * ENNReal.ofReal fee) :=
  adaptive_with ht hn h select n

def AfterSetup (P : Profile p) (D : Tables p) (bits : ℕ) :=
  ∀ select : Select p, CloseTo (sampled (concrete P D) select 1)
    (sampled (reference P) select 1) (ENNReal.ofReal (1/2^bits))

theorem small_target :
    AfterSetup smallProfile (generated smallProfile factors smallInitialized) 35 := by
  intro select
  apply (adaptive rfl (by decide) small_within select 1).mono
  rw [Nat.cast_one,one_mul]
  exact plus le_rfl small_admission (by norm_num) (by norm_num [shortFee]) (by norm_num [shortFee])

theorem noisy_target :
    AfterSetup noisyProfile (generated noisyProfile factors noisyInitialized) 35 := by
  intro select
  apply (adaptive rfl (by decide) noisy_within select 1).mono
  rw [Nat.cast_one,one_mul]
  exact plus le_rfl noisy_admission (by norm_num) (by norm_num [shortFee]) (by norm_num [shortFee])

theorem calendar_target :
    AfterSetup calendarProfile (generated calendarProfile factors calendarInitialized) 23 := by
  intro select
  apply (adaptive rfl (by decide) calendar_within select 1).mono
  rw [Nat.cast_one,one_mul]
  exact plus le_rfl calendar_admission (by norm_num) (by norm_num [longFee]) (by norm_num [longFee])

#print axioms small_target
#print axioms noisy_target
#print axioms calendar_target
#print axioms adaptive
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

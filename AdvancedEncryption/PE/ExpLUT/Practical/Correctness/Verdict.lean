import PE.ExpLUT.Practical.Correctness.Transcript

/-! No incorrect bit on any authorized tape. Abort is a distinct protocol result
and has its own probability. This property applies also to deterministic
test tapes and any choice of the retry schedule represented by a key body. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

open BlockSampler SigabaNeo.Encode Cslib.Probability
variable {f : Factors} (H : Fits p) (body : KeyBody p f) (F : FinitePE.BP p)
  (x : Attr p) (b : Bool)

def Aborted (y : Core.Transcript) := y.1 = [] ∨ y.2.1 = [] ∨ y.2.2.1 = []

/-- An empty output occurs exactly at an upstream abort. Every other output
is the original one-bit message. -/
def Verdict (b : Bool) (y : Core.Transcript) :=
  (y.2.2.2 = [] ↔ Aborted y) ∧ (y.2.2.2 = [b] ↔ ¬ Aborted y)

theorem enc_ne_nil {α : Type} {c : Codec α} (hc : 0 < c.bits) (z : α) :
    c.code.enc z ≠ [] :=
  List.length_pos_iff.mp ((c.code.length z).symm ▸ hc : 0 < (c.code.enc z).length)

theorem predicted (A : Option (PK p × Trap p)) (u v : List Bool) :
    Verdict b (predict H body F x b A u v) := by
  cases A with
  | none => simp [predict, report, Verdict, Aborted, Codec.put]
  | some z =>
    obtain ⟨hp,hk,hc⟩ := codes_pos H
    have h₀ := enc_ne_nil (master_pos H)
    have h₁ := enc_ne_nil hk
    have h₂ := enc_ne_nil hc
    dsimp only [predict, Option.bind_some]
    cases body.run F z.1 z.2 u <;> cases enc f x b z.1 v <;>
      simp [report, Verdict, Aborted, Codec.put, h₀, h₁, h₂]

theorem support (margin : Safe p) (auth : F.result x = 0) {y : Core.Transcript}
    (hy : y ∈ ((protocol H body).tmJoint (wiring H F x b)).support) : Verdict b y := by
  rw [joint H body F x b margin auth, PMF.mem_support_map_iff] at hy
  obtain ⟨w,_,rfl⟩ := hy
  exact predicted H body F x b _ _ _

def Wrong (b : Bool) := {y : Core.Transcript | y.2.2.2 ≠ [] ∧ y.2.2.2 ≠ [b]}

theorem no_wrong {μ : PMF Core.Transcript} (h : ∀ y ∈ μ.support, Verdict b y) :
    μ.toOuterMeasure (Wrong b) = 0 := by
  apply (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr
  apply Set.disjoint_left.mpr
  intro y hy hw
  exact hw.2 ((h y hy).2.mpr (fun e => hw.1 ((h y hy).1.mpr e)))

def Verified (H : Fits p) (C : Core p) :=
  ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool), F.result x = 0 →
    (∀ w, Verdict b (C.transcript (wiring H F x b) w)) ∧
    (∀ y ∈ (C.tmJoint (wiring H F x b)).support, Verdict b y) ∧
    (C.tmJoint (wiring H F x b)).toOuterMeasure (Wrong b) = 0

theorem verify (margin : Safe p) : Verified H (protocol H body) := by
  intro F x b auth
  have hv : ∀ y ∈ ((protocol H body).tmJoint (wiring H F x b)).support, Verdict b y :=
    fun _ => support H body F x b margin auth
  refine ⟨?_,hv,no_wrong b hv⟩
  intro w
  rw [transcript H body F x b margin auth]
  exact predicted H body F x b _ _ _

variable (P : SpectralSampler.Profile p) (D : Tables p)

theorem original_verified (f : Factors) (margin : Safe p) :
    Verified H (FinitePE.core H P f D) :=
  verify H (original H P f D) margin

theorem indexed_verified (a : Extension.Profile) (extra : ℕ) (margin : Safe p) :
    Verified H (Extension.indexedCore H P D a extra) :=
  verify H (indexed H P D a extra) margin

theorem retried_verified (a : Extension.Profile) (r : ℕ) (margin : Safe p) :
    Verified H (ColumnRetry.core H P D r a) :=
  verify H (retried H P D a r) margin

/-- Closed specifications. There are no error-witness, spectral, sampler
or machine-refinement hypotheses in these statements. -/
theorem small_verified :
    Verified small_fits smallPE ∧ Verified small_fits ColumnRetry.small23 :=
  ⟨original_verified small_fits smallProfile (generated smallProfile factors smallInitialized)
    factors small_safe,
   retried_verified small_fits smallProfile (generated smallProfile factors smallInitialized)
    Extension.short 23 small_safe⟩

theorem noisy_verified :
    Verified noisy_fits noisyPE ∧ Verified noisy_fits ColumnRetry.noisy23 :=
  ⟨original_verified noisy_fits noisyProfile (generated noisyProfile factors noisyInitialized)
    factors noisy_safe,
   retried_verified noisy_fits noisyProfile (generated noisyProfile factors noisyInitialized)
    Extension.short 23 noisy_safe⟩

theorem calendar_verified :
    Verified calendar_fits calendarPE ∧ Verified calendar_fits Extension.calendarFivePE ∧
    Verified calendar_fits ColumnRetry.calendar23 ∧ Verified calendar_fits ColumnRetry.calendar64 :=
  ⟨original_verified calendar_fits calendarProfile
    (generated calendarProfile factors calendarInitialized) factors calendar_safe,
   indexed_verified calendar_fits calendarProfile
    (generated calendarProfile factors calendarInitialized) Extension.long 4 calendar_safe,
   retried_verified calendar_fits calendarProfile
    (generated calendarProfile factors calendarInitialized) Extension.long 23 calendar_safe,
   retried_verified calendar_fits calendarProfile
    (generated calendarProfile factors calendarInitialized) Extension.long 64 calendar_safe⟩

#print axioms predicted
#print axioms support
#print axioms no_wrong
#print axioms small_verified
#print axioms noisy_verified
#print axioms calendar_verified
end
end AdvancedEncryption.ExpLUT.Practical.Correctness

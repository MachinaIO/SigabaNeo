import PE.ExpLUT.Practical.FastWords.Apply

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

open BlockSampler
variable {w : Inputs}

structure Finished (d : ℕ) (w : Inputs) (I : Input p) (P : Profile p) : Prop where
  init : initOK w
  trap : ∀ j k i, storeOK (trapC d I.T j k i)
  initial : ∀ j i k, k ≤ i → (assembly d w I.T j i k).valid
  pivots : ∀ j, AllSteps (assembly d w I.T j)
  packed : ∀ j i k, storeOK (lowerC d w I.T j i k)
  white : ∀ x i j, (whiteFFT d P x i j).valid
  apply : ∀ x i j, (applySlot d w I.T P x i j).valid
  final : ∀ x i, (output d w I.T P x i).valid
  emitted : ∀ x i, Good (output d w I.T P x i).re (rawCenters d I P x i)
  guard : ∀ x i, (output d w I.T P x i).re.mag.hi.val < 2^60

theorem done (c : Config d I P w) : Finished d w I P := by
  refine ⟨(scale_correct c.words c.bits c.certificate.scale).1,trap_store c,
    fun j i k h => (assembly_rel c j i k h).valid,all_steps c,lower_store c,
    fun x i j => (white_fft c x i j).valid,fun x i j => (apply_rel c x i j).valid,
    fun x i => (output_rel c x i).valid,center_good c,?_⟩
  intro x i
  have h := center_limit c x i
  rw [← (center_good c x i).mag,FixedPoint.Limbs.Pair.val] at h
  unfold FixedPoint.Limbs.radix at h
  omega

def wordCenters (d : ℕ) (w : Inputs) (T : Trap p) (P : Profile p) (x : Seeds P) (i : Coordinate p) :=
  (output d w T P x i).re.val

theorem center_eq (a : Finished d w I P) : wordCenters d w I.T P = rawCenters d I P :=
  funext fun x => funext fun i => (a.emitted x i).val

def wordScheme (d : ℕ) (w : Inputs) (I : Input p) (P : Profile p) : Scheme p :=
  { rawScheme d I P with transform := wordCenters d w I.T P }

theorem scheme_eq (a : Finished d w I P) : wordScheme d w I P = rawScheme d I P := by
  rw [wordScheme,center_eq a]
  rfl

open Cslib SigabaNeo.Encode SigabaNeo.Tape.Reject FiniteSampler

def wordColumn (d : ℕ) (w : Inputs) (I : Input p) (P : Profile p) (D : Tables p) : Draw (Option (Column p)) :=
  (FiniteSampler.perturb D (wordScheme d w I P)).attempt (FiniteSampler.width * (GPV.schedule p).length) fun y =>
    let v := syndrome I y
    ((steps D v (GPV.schedule p) ⟨0,0⟩).map
      (Option.map fun z => y + stack I.T (finish P.ok v z))).read

theorem column_eq (a : Finished d w I P) (D : Tables p) :
    wordColumn d w I P D = rawColumn d I P D := by
  rw [wordColumn,scheme_eq a,rawColumn]

open Source

theorem small_config (I : Input small) (ha : Admitted smallProfile I.T 340) :
    Config 3 I smallProfile smallBytes := by
  refine ⟨⟨_,small_plan⟩,by decide,by decide,rfl,small_surrogate,small_loaded,small_checked I ha,?_⟩
  exact ((small_numbers smallProfile rfl rfl rfl rfl rfl rfl rfl small_table_bound).check I.T ha).size.trans (by norm_num)

theorem small_finished (I : Input small) (ha : Admitted smallProfile I.T 340) :
    Finished 3 smallBytes I smallProfile := done (small_config I ha)

local instance : NeZero small.q := ⟨by decide +kernel⟩

theorem small_word_column (I : Input small) (ha : Admitted smallProfile I.T 340) :
    CloseTo (wordColumn 3 smallBytes I smallProfile (generated smallProfile factors smallInitialized)).law
      ((ideal I smallProfile.ok).map some) (ENNReal.ofReal (85/10^13)) := by
  rw [column_eq (small_finished I ha)]
  exact small_integer_column I ha

theorem noisy_config (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    Config 3 I noisyProfile smallBytes := by
  refine ⟨⟨_,noisy_plan⟩,by decide,by decide,rfl,noisy_surrogate,noisy_loaded,noisy_checked I ha,?_⟩
  exact ((small_numbers noisyProfile rfl rfl rfl rfl rfl rfl rfl noisy_table_bound).check I.T ha).size.trans (by norm_num)

theorem noisy_finished (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    Finished 3 smallBytes I noisyProfile := done (noisy_config I ha)

local instance : NeZero smallNoisy.q := ⟨by decide +kernel⟩

theorem noisy_word_column (I : Input smallNoisy) (ha : Admitted noisyProfile I.T 340) :
    CloseTo (wordColumn 3 smallBytes I noisyProfile (generated noisyProfile factors noisyInitialized)).law
      ((ideal I noisyProfile.ok).map some) (ENNReal.ofReal (85/10^13)) := by
  rw [column_eq (noisy_finished I ha)]
  exact noisy_integer_column I ha

theorem calendar_config (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    Config 14 I calendarProfile calendarBytes := by
  refine ⟨⟨_,calendar_plan⟩,by decide,by decide,rfl,calendar_surrogate,calendar_loaded,calendar_checked I ha,?_⟩
  exact ((calendar_numbers calendarProfile rfl rfl rfl rfl rfl rfl rfl calendar_table_bound).check I.T ha).size.trans (by norm_num)

theorem calendar_finished (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    Finished 14 calendarBytes I calendarProfile := done (calendar_config I ha)

local instance : NeZero calendar.q := ⟨by decide +kernel⟩

theorem calendar_word_column (I : Input calendar) (ha : Admitted calendarProfile I.T 21000) :
    CloseTo (wordColumn 14 calendarBytes I calendarProfile (generated calendarProfile factors calendarInitialized)).law
      ((ideal I calendarProfile.ok).map some) (ENNReal.ofReal (117/10^9)) := by
  rw [column_eq (calendar_finished I ha)]
  exact calendar_integer_column I ha

end
end AdvancedEncryption.ExpLUT.Practical.FastWords

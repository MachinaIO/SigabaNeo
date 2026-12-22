import PE.ExpLUT.Practical.CircuitUniformRationalJobs

/-! Rational public invocation for generated spectral profiles. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open SpectralSampler BlockSampler
namespace Public
variable (D : Public) (c : D.Certificate)
def rationalArgs (i : ℕ) (j : StageId) :=
  RationalTape.input ((D.p.betaG + 1 : ℚ)*trapdoorStdDev) trapdoorStdDev i D.p.tMax (D.calibrated c) (D.schedule.query j)
def rationalGenerator := RationalTape.generate c.fits (D.init c) D.fieldWidth

def RationalOutput (i : ℕ) (j : StageId) (s : Stage) : Prop :=
  Pipeline RationalTape.encWork (D.rationalGenerator c) ∧
  Assembler.Implements (D.rationalGenerator c (D.rationalArgs c i j)) s

theorem exact_rational {i : ℕ} (g : D.data = Tables.profileData D.p i) (j : StageId) :
    D.RationalOutput c i j (select (D.target c) j) := by
  refine ⟨RationalTape.effective c.fits (D.init c) D.fieldWidth,?_⟩
  rw [rationalGenerator,rationalArgs,RationalTape.generate,Function.comp_apply,
    RationalTape.expand_eq (D.calibrated c) (i := i) (m := 24*2^48) g]
  exact (D.exact_calibrated c j).2

end Public

namespace Tables
open SpectralSampler PreimageSampling FinitePE
variable {p : Params} {P : Profile p} {d : ℕ}

private theorem rationalAlign (s : Schedule) (h : Fits p) {R : Profile p}
    {f : BlockSampler.Factors} (z : BlockSampler.Initialized P factors)
    (w : BlockSampler.Initialized R f) (e : P = R) (g : f = factors) :
    (match s with
     | .classical v => FinitePE.core h R (fun i => v[i]) (BlockSampler.generated R f w)
     | .indexed a r => Extension.indexedCore h R (BlockSampler.generated R f w) a r
     | .retry a r => ColumnRetry.core h R (BlockSampler.generated R f w) r a) = wanted h z s := by
  subst R f
  cases s <;> rfl

theorem rationalRuns (s : Schedule) (h : Fits p) (z : BlockSampler.Initialized P factors)
    (a : KeyNet.Matches (profileData p d) P) (j : StageId) :
    Public.RationalOutput (parameters p d s) (certified s h z a) d j (select (wanted h z s) j) := by
  have e : (parameters p d s).target (certified s h z a) = wanted h z s := by
    apply rationalAlign s h z (certified s h z a).initialized
    · exact (Erased.out_mk _).symm
    · exact Public.pack_table _ _ _
  rw [←e]
  apply Public.exact_rational
  unfold parameters
  rw [Public.pack_data]
  rfl

theorem base_rationalRuns (h : Fits p) (z : BlockSampler.Initialized P factors)
    (a : KeyNet.Matches (profileData p d) P) (j : StageId) :
    Public.RationalOutput (parameters p d classical) (certified classical h z a) d j
      (select (FinitePE.core h P factors (BlockSampler.generated P factors z)) j) := by
  have v := rationalRuns classical h z a j
  have k : (fun i : Fin 70 => (Vector.ofFn factors)[i]) = factors := by
    funext i
    exact Vector.getElem_ofFn i.isLt
  have e : wanted h z classical =
      FinitePE.core h P factors (BlockSampler.generated P factors z) := by
    unfold classical
    rw [wanted,k]
  rwa [e] at v

theorem smallPE_rational (j : StageId) :
    Public.RationalOutput (parameters small 3 classical) (smallCert classical) 3 j
      (select smallPE j) :=
  base_rationalRuns small_fits smallInitialized small_ok j

theorem noisyPE_rational (j : StageId) :
    Public.RationalOutput (parameters smallNoisy 3 classical) (noisyCert classical) 3 j
      (select noisyPE j) :=
  base_rationalRuns noisy_fits noisyInitialized noisy_ok j

theorem calendarPE_rational (j : StageId) :
    Public.RationalOutput (parameters calendar 14 classical) (calendarCert classical) 14 j
      (select calendarPE j) :=
  base_rationalRuns calendar_fits calendarInitialized calendar_ok j

theorem calendarFivePE_rational (j : StageId) :
    Public.RationalOutput (parameters calendar 14 (.indexed Extension.long 4)) (calendarCert (.indexed Extension.long 4)) 14 j
      (select Extension.calendarFivePE j) :=
  rationalRuns (.indexed Extension.long 4) calendar_fits calendarInitialized calendar_ok j

theorem small23_rational (j : StageId) :
    Public.RationalOutput (parameters small 3 (.retry Extension.short 23)) (smallCert (.retry Extension.short 23)) 3 j
      (select ColumnRetry.small23 j) :=
  rationalRuns (.retry Extension.short 23) small_fits smallInitialized small_ok j

theorem noisy23_rational (j : StageId) :
    Public.RationalOutput (parameters smallNoisy 3 (.retry Extension.short 23)) (noisyCert (.retry Extension.short 23)) 3 j
      (select ColumnRetry.noisy23 j) :=
  rationalRuns (.retry Extension.short 23) noisy_fits noisyInitialized noisy_ok j

theorem calendar23_rational (j : StageId) :
    Public.RationalOutput (parameters calendar 14 (.retry Extension.long 23)) (calendarCert (.retry Extension.long 23)) 14 j
      (select ColumnRetry.calendar23 j) :=
  rationalRuns (.retry Extension.long 23) calendar_fits calendarInitialized calendar_ok j

theorem calendar64_rational (j : StageId) :
    Public.RationalOutput (parameters calendar 14 (.retry Extension.long 64)) (calendarCert (.retry Extension.long 64)) 14 j
      (select ColumnRetry.calendar64 j) :=
  rationalRuns (.retry Extension.long 64) calendar_fits calendarInitialized calendar_ok j

end Tables
end ExpLUTSaved.Uniform

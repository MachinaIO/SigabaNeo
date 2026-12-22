import PE.ExpLUT.Practical.CircuitUniformTables

/-! Specialization to the named project cores. These are uses of the
same algorithm, without profiling-dependent control in the compiler. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Tables
open SpectralSampler PreimageSampling FinitePE
variable {p : Params} {P : Profile p} {d : ℕ}

noncomputable def wanted (h : Fits p) (z : BlockSampler.Initialized P factors) :
    Schedule → Core p
  | .classical w => FinitePE.core h P (fun i => w[i]) (BlockSampler.generated P factors z)
  | .indexed a r => Extension.indexedCore h P (BlockSampler.generated P factors z) a r
  | .retry a r => ColumnRetry.core h P (BlockSampler.generated P factors z) r a

private theorem same (s : Schedule) (h : Fits p) {R : Profile p}
    {f : BlockSampler.Factors} (z : BlockSampler.Initialized P factors)
    (w : BlockSampler.Initialized R f) (e : P = R) (g : f = factors) :
    (match s with
     | .classical v => FinitePE.core h R (fun i => v[i]) (BlockSampler.generated R f w)
     | .indexed a r => Extension.indexedCore h R (BlockSampler.generated R f w) a r
     | .retry a r => ColumnRetry.core h R (BlockSampler.generated R f w) r a) = wanted h z s := by
  subst R f
  cases s <;> rfl

theorem generates (s : Schedule) (h : Fits p) (z : BlockSampler.Initialized P factors)
    (a : KeyNet.Matches (profileData p d) P) (j : StageId) :
    ((parameters p d s).generate (certified s h z a) j).Realizes (select (wanted h z s) j) := by
  have e : (parameters p d s).target (certified s h z a) = wanted h z s := by
    apply same s h z (certified s h z a).initialized
    · exact (Erased.out_mk _).symm
    · exact Public.pack_table _ _ _
  rw [←e]
  exact Public.correct _ _ _

theorem base_generates (h : Fits p) (z : BlockSampler.Initialized P factors)
    (a : KeyNet.Matches (profileData p d) P) (j : StageId) :
    ((parameters p d classical).generate (certified classical h z a) j).Realizes
      (select (FinitePE.core h P factors (BlockSampler.generated P factors z)) j) := by
  have v := generates classical h z a j
  have k : (fun i : Fin 70 => (Vector.ofFn factors)[i]) = factors := by
    funext i
    exact Vector.getElem_ofFn i.isLt
  have e : wanted h z classical =
      FinitePE.core h P factors (BlockSampler.generated P factors z) := by
    unfold classical
    rw [wanted,k]
  rwa [e] at v

theorem smallPE_generated (j : StageId) :
    ((parameters small 3 classical).generate (smallCert classical) j).Realizes
      (select smallPE j) :=
  base_generates small_fits smallInitialized small_ok j

theorem noisyPE_generated (j : StageId) :
    ((parameters smallNoisy 3 classical).generate (noisyCert classical) j).Realizes
      (select noisyPE j) :=
  base_generates noisy_fits noisyInitialized noisy_ok j

theorem calendarPE_generated (j : StageId) :
    ((parameters calendar 14 classical).generate (calendarCert classical) j).Realizes
      (select calendarPE j) :=
  base_generates calendar_fits calendarInitialized calendar_ok j

theorem calendarFivePE_generated (j : StageId) :
    ((parameters calendar 14 (.indexed Extension.long 4)).generate (calendarCert (.indexed Extension.long 4)) j).Realizes
      (select Extension.calendarFivePE j) :=
  generates (.indexed Extension.long 4) calendar_fits calendarInitialized calendar_ok j

theorem small23_generated (j : StageId) :
    ((parameters small 3 (.retry Extension.short 23)).generate (smallCert (.retry Extension.short 23)) j).Realizes
      (select ColumnRetry.small23 j) :=
  generates (.retry Extension.short 23) small_fits smallInitialized small_ok j

theorem noisy23_generated (j : StageId) :
    ((parameters smallNoisy 3 (.retry Extension.short 23)).generate (noisyCert (.retry Extension.short 23)) j).Realizes
      (select ColumnRetry.noisy23 j) :=
  generates (.retry Extension.short 23) noisy_fits noisyInitialized noisy_ok j

theorem calendar23_generated (j : StageId) :
    ((parameters calendar 14 (.retry Extension.long 23)).generate (calendarCert (.retry Extension.long 23)) j).Realizes
      (select ColumnRetry.calendar23 j) :=
  generates (.retry Extension.long 23) calendar_fits calendarInitialized calendar_ok j

theorem calendar64_generated (j : StageId) :
    ((parameters calendar 14 (.retry Extension.long 64)).generate (calendarCert (.retry Extension.long 64)) j).Realizes
      (select ColumnRetry.calendar64 j) :=
  generates (.retry Extension.long 64) calendar_fits calendarInitialized calendar_ok j

end Tables
end ExpLUTSaved.Uniform

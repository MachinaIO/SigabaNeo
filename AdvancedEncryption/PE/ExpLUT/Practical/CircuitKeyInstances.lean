import PE.ExpLUT.Practical.CircuitKeyIndexedCost
import PE.ExpLUT.Practical.MarginRetry

/-! Concrete multi-candidate cores. Existence uses no assumptions
about setup success, pivot signs, or the distribution of trapdoors. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open CDT.Moving
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits P k) (W : WideEnough p k)
  (z : BlockSampler.Initialized P f) {A : S → Input p}
open DecNet
open SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
open CoinLoader.Gates Cslib.Probability
variable {a : Extension.Profile}
namespace Indexed
variable {x y w : S → Extension.Word}

theorem indexedExists (h : FinitePE.Fits p) (z : BlockSampler.Initialized P f)
    (l : Roots P) (a : Extension.Profile) (r : ℕ) :
    ∃ k, Limits P k ∧ WideEnough p k ∧
      ∃ C : Circuit (Extension.indexedCore h P (BlockSampler.generated P f z) a r).keyGen,
        Size h (Extension.allocated p r) (work p k a r) (run h z a r) C := by
  obtain ⟨k,L,W⟩ := allWidths h z l
  exact ⟨k,L,W,indexedKey h L W z a r⟩

theorem retryExists (h : FinitePE.Fits p) (z : BlockSampler.Initialized P f)
    (l : Roots P) (a : Extension.Profile) (r : ℕ) :
    ∃ k, Limits P k ∧ WideEnough p k ∧
      ∃ C : Circuit (ColumnRetry.core h P (BlockSampler.generated P f z) r a).keyGen,
        Size h (ColumnRetry.allocation p r) (retryWork p k a r) (retryRun h z a r) C := by
  obtain ⟨k,L,W⟩ := allWidths h z l
  exact ⟨k,L,W,retryKey h L W z a r⟩

theorem calendarFiveKey :
    ∃ k, Limits calendarProfile k ∧ WideEnough calendar k ∧
      ∃ C : Circuit Extension.calendarFivePE.keyGen,
        Size calendar_fits (Extension.allocated calendar 4) (work calendar k Extension.long 4)
          (run calendar_fits calendarInitialized Extension.long 4) C :=
  indexedExists calendar_fits calendarInitialized calendarRoots Extension.long 4

theorem small23Key :
    ∃ k, Limits smallProfile k ∧ WideEnough AdvancedEncryption.ExpLUT.Practical.small k ∧
      ∃ C : Circuit ColumnRetry.small23.keyGen,
        Size small_fits (ColumnRetry.allocation AdvancedEncryption.ExpLUT.Practical.small 23)
          (retryWork AdvancedEncryption.ExpLUT.Practical.small k Extension.short 23)
          (retryRun small_fits smallInitialized Extension.short 23) C :=
  retryExists small_fits smallInitialized smallRoots Extension.short 23

theorem noisy23Key :
    ∃ k, Limits noisyProfile k ∧ WideEnough smallNoisy k ∧
      ∃ C : Circuit ColumnRetry.noisy23.keyGen,
        Size noisy_fits (ColumnRetry.allocation smallNoisy 23)
          (retryWork smallNoisy k Extension.short 23)
          (retryRun noisy_fits noisyInitialized Extension.short 23) C :=
  retryExists noisy_fits noisyInitialized noisyRoots Extension.short 23

theorem calendar23Key :
    ∃ k, Limits calendarProfile k ∧ WideEnough calendar k ∧
      ∃ C : Circuit ColumnRetry.calendar23.keyGen,
        Size calendar_fits (ColumnRetry.allocation calendar 23)
          (retryWork calendar k Extension.long 23)
          (retryRun calendar_fits calendarInitialized Extension.long 23) C :=
  retryExists calendar_fits calendarInitialized calendarRoots Extension.long 23

theorem calendar64Key :
    ∃ k, Limits calendarProfile k ∧ WideEnough calendar k ∧
      ∃ C : Circuit ColumnRetry.calendar64.keyGen,
        Size calendar_fits (ColumnRetry.allocation calendar 64)
          (retryWork calendar k Extension.long 64)
          (retryRun calendar_fits calendarInitialized Extension.long 64) C :=
  retryExists calendar_fits calendarInitialized calendarRoots Extension.long 64

end Indexed
end
end ExpLUTSaved.KeyNet

import PE.ExpLUT.Practical.Correctness.FileBytes
import PE.ExpLUT.Practical.Correctness.ProfileFiles

/-! Generation, serialization and validated reload preserve the exact four programs with probability one. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler CoinLoader ExpLUTSaved.Uniform
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {p : Params}

def split (q : List Bool × List Bool × List Bool × List Bool) : Files
  | .setup => q.1
  | .keyGen => q.2.1
  | .enc => q.2.2.1
  | .dec => q.2.2.2

theorem split_tuple (f : Files) : split (tuple f) = f := by
  funext j
  cases j <;> rfl

/-- Run the generator, write four files and read them back. -/
noncomputable def deliver (u : Builder) (args : Files) :=
  (generate u.machine args).map (read ∘ put ∘ split)

structure Ready (u : Builder) (H : Fits p) (args f : Files) (C : Core p) : Prop where
  generated : Generated u H args f C
  loaded : read (put f) = some f

variable {f args : Files} {u : Builder} {H : Fits p} {C : Core p}
theorem Ready.exact (h : Ready u H args f C) :
    deliver u args = PMF.pure (some f) := by
  rw [deliver,h.generated.2.1,PMF.pure_map,Function.comp_apply,Function.comp_apply,
    split_tuple,h.loaded]

theorem ready {P : SpectralSampler.Profile p} {d : ℕ} (H : Fits p) (z : Initialized P factors)
    (a : ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData p d) P)
    (s : Mode) (u : Builder) (margin : Safe p) :
    Ready u H (supply H z a s) (emit H z a s) (Tables.wanted H z s) :=
  ⟨sourced H z a s u margin,read_put (emitted H z a s)⟩

theorem smallPE_ready (u : Builder) :
    Ready u small_fits smallPERequest smallPEFiles smallPE :=
  ⟨smallPE_generated u,read_put (emitted small_fits smallInitialized Tables.small_ok Cached.classical)⟩

theorem noisyPE_ready (u : Builder) :
    Ready u noisy_fits noisyPERequest noisyPEFiles noisyPE :=
  ⟨noisyPE_generated u,read_put (emitted noisy_fits noisyInitialized Tables.noisy_ok Cached.classical)⟩

theorem calendarPE_ready (u : Builder) :
    Ready u calendar_fits calendarPERequest calendarPEFiles calendarPE :=
  ⟨calendarPE_generated u,read_put (emitted calendar_fits calendarInitialized Tables.calendar_ok Cached.classical)⟩

theorem small23_ready (u : Builder) :
    Ready u small_fits small23Request small23Files ColumnRetry.small23 :=
  ⟨small23_generated u,read_put (emitted small_fits smallInitialized Tables.small_ok (.retry Extension.short 23))⟩

theorem noisy23_ready (u : Builder) :
    Ready u noisy_fits noisy23Request noisy23Files ColumnRetry.noisy23 :=
  ⟨noisy23_generated u,read_put (emitted noisy_fits noisyInitialized Tables.noisy_ok (.retry Extension.short 23))⟩

theorem calendarFivePE_ready (u : Builder) :
    Ready u calendar_fits calendarFivePERequest calendarFivePEFiles Extension.calendarFivePE :=
  ⟨calendarFivePE_generated u,read_put (emitted calendar_fits calendarInitialized Tables.calendar_ok (.indexed Extension.long 4))⟩

theorem calendar23_ready (u : Builder) :
    Ready u calendar_fits calendar23Request calendar23Files ColumnRetry.calendar23 :=
  ⟨calendar23_generated u,read_put (emitted calendar_fits calendarInitialized Tables.calendar_ok (.retry Extension.long 23))⟩

theorem calendar64_ready (u : Builder) :
    Ready u calendar_fits calendar64Request calendar64Files ColumnRetry.calendar64 :=
  ⟨calendar64_generated u,read_put (emitted calendar_fits calendarInitialized Tables.calendar_ok (.retry Extension.long 64))⟩

#print axioms Ready.exact
#print axioms ready
#print axioms smallPE_ready
#print axioms noisyPE_ready
#print axioms calendarPE_ready
#print axioms small23_ready
#print axioms noisy23_ready
#print axioms calendarFivePE_ready
#print axioms calendar23_ready
#print axioms calendar64_ready

end AdvancedEncryption.ExpLUT.Practical.Correctness.Listing

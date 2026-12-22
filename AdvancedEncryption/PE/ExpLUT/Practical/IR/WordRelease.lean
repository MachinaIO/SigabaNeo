import PE.ExpLUT.Practical.IR.WordDistance

/-! Consolidated three-profile release for a direct word bank and any retry template. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open SpectralSampler Correctness
open Reliability.CalendarTape
variable {P : Profile p} (H : FinitePE.Fits p) (z : Initialized P factors) (m : Template)
  (q : Settings P) (h : Eval.Two p) (init : ℕ → Buffer)

open Cslib.Probability SigabaNeo SigabaNeo.Tape.Reject
open Reliability AnchorTail ConcreteSpectral
variable [NeZero p.q]

/-- One contract includes the executable public gate, the semantics of
every tape (also for unauthorized inputs), and the one-query PMF. -/
structure Release (H : FinitePE.Fits p) [NeZero p.q] {P : Profile p}
    (z : Initialized P factors) (m : Template) (q : Settings P) (C : Core p) (d : ℝ) : Prop where
  valid : ∀ F x b, (wiring H F x b).Valid C
  correct : Verified H C
  fixed : ∀ w t, sourceRun (guarded H z m q) source w t = some (C.transcript w t)
  fair : ∀ F x b, (BitString.uniformList C.tapeLength).map
    (sourceRun (guarded H z m q) source (wiring H F x b)) =
    (C.tmJoint (wiring H F x b)).map some
  admitted : ∀ F x b t, eligible q t → C.transcript (wiring H F x b) t =
    (machine (configured H z m.sampling)).transcript (wiring H F x b) t
  close : Compared H C P (extensionLaw p m) (attempts m) d

theorem release (ok : Word.Certified q) (safe : Safe p) {s e a d : ℝ}
    (cover : ∀ T, Source.Admitted P T s → q.accepts T = true)
    (fee : Fees P (generated P factors z) s e a d) :
    Release H z m q (installation H z m q h init) d := by
  have g (F : FinitePE.BP p) (x : Attr p) (b : Bool) :
      (wiring H F x b).Valid (installation H z m q h init) := by
    rw [installed H z m q h init ok]
    exact Correctness.valid H _ F x b
  exact ⟨g,verified H z m q h init ok safe,parsed H z m q h init ok source_supported,
    fun F x b => law H z m q h init ok _ (g F x b),unguarded H z m q h init ok,
    distance H z m q h init ok cover fee⟩

local instance : NeZero small.q := ⟨small_fits.hq.ne'⟩
local instance : NeZero smallNoisy.q := ⟨noisy_fits.hq.ne'⟩
local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

theorem small_cover (T : Trap small) (h : Source.Admitted smallProfile T 340) :
    smallSettings.accepts T = true := by
  dsimp only [smallSettings]
  rw [Source.ExactCap.small_iff]
  exact h

theorem noisy_cover (T : Trap smallNoisy) (h : Source.Admitted noisyProfile T 340) :
    noisySettings.accepts T = true := by
  dsimp only [noisySettings]
  rw [Source.ExactCap.noisy_iff]
  exact h

theorem calendar_cover (T : Trap calendar) (h : Source.Admitted calendarProfile T 21000) :
    calendarSettings.accepts T = true := by
  dsimp only [calendarSettings]
  rw [Source.ExactCap.calendar_iff]
  exact h

def compactWords := installation small_fits smallInitialized m smallSettings Backend.smallTwo init
def noisyWords := installation noisy_fits noisyInitialized m noisySettings Backend.noisyTwo init
def calendarWords := installation calendar_fits calendarInitialized m calendarSettings Backend.calendarTwo init

theorem small_release :
    Release small_fits smallInitialized m smallSettings (compactWords m init) shortJoint := by
  exact release small_fits smallInitialized m smallSettings Backend.smallTwo init
    small_certified (s:=340) (e:=shortFee) (a:=12011/10^15) (d:=shortJoint) small_safe small_cover small_fees

theorem noisy_release :
    Release noisy_fits noisyInitialized m noisySettings (noisyWords m init) shortJoint := by
  exact release noisy_fits noisyInitialized m noisySettings Backend.noisyTwo init
    noisy_certified (s:=340) (e:=shortFee) (a:=12011/10^15) (d:=shortJoint) noisy_safe noisy_cover noisy_fees

theorem calendar_release :
    Release calendar_fits calendarInitialized m calendarSettings (calendarWords m init) longJoint := by
  exact release calendar_fits calendarInitialized m calendarSettings Backend.calendarTwo init
    calendar_certified (s:=21000) (e:=longFee) (a:=43906/10^19) (d:=longJoint) calendar_safe
    calendar_cover calendar_fees

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR

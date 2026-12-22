import PE.ExpLUT.Practical.IR.Encoding
import PE.ExpLUT.Practical.MarginRetry

/-! All deployment modes of the common graph. The indexed, column-retry and radix-two laws allow arbitrary counts. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

variable {P : SpectralSampler.Profile p}

/-- Specialization changes arithmetic tables and reservations. The
syntax and the links to inputs stay the same across profiles. -/
def configured (H : Fits p) (z : Initialized P factors) (s : Sampling) : Config p :=
  ⟨H, P, generated P factors z, s, fun _ => true⟩

variable (H : Fits p) (z : Initialized P factors)

theorem plain : machine (configured H z .plain) =
    FinitePE.core H P factors (generated P factors z) := by rw [machine_eq]; rfl

theorem indexed (a : Extension.Profile) (e : ℕ) :
    machine (configured H z (.indexed a e)) =
    Extension.indexedCore H P (generated P factors z) a e := by rw [machine_eq]; rfl

theorem retry (a : Extension.Profile) (r : ℕ) :
    machine (configured H z (.retry a r)) =
    ColumnRetry.core H P (generated P factors z) r a := by rw [machine_eq]; rfl

theorem radix (a : Extension.Profile) (d r e : ℕ) :
    machine (configured H z (.radix a d r e)) =
    Reliability.RadixTwo.core d P (generated P factors z) r H a e := by
  rw [machine_eq]
  rfl

def smallConfig := configured small_fits smallInitialized
def noisyConfig := configured noisy_fits noisyInitialized
def calendarConfig := configured calendar_fits calendarInitialized

theorem suite :
    machine (smallConfig .plain) = smallPE ∧
    machine (noisyConfig .plain) = noisyPE ∧
    machine (calendarConfig .plain) = calendarPE ∧
    machine (smallConfig (.retry Extension.short 23)) = ColumnRetry.small23 ∧
    machine (noisyConfig (.retry Extension.short 23)) = ColumnRetry.noisy23 ∧
    machine (calendarConfig (.indexed Extension.long 4)) = Extension.calendarFivePE ∧
    machine (calendarConfig (.retry Extension.long 23)) = ColumnRetry.calendar23 ∧
    machine (calendarConfig (.retry Extension.long 64)) = ColumnRetry.calendar64 :=
  ⟨plain _ _,plain _ _,plain _ _,retry _ _ _ _,retry _ _ _ _,indexed _ _ _ _,
    retry _ _ _ _,retry _ _ _ _⟩

end
end AdvancedEncryption.ExpLUT.Practical.IR

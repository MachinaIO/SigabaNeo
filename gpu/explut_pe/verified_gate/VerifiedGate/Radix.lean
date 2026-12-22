import VerifiedGate.Store
import VerifiedGate.Concrete
import PE.ExpLUT.Practical.Reliability.CalendarFastMachines

/-! Apply the serialized PTX verifier to the fast transform and both calendar policies. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.FinitePE
open AdvancedEncryption.ExpLUT.Practical.Correctness
open AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Radix
open CalendarTape
variable {r : Nat}

/-- One set of gates covers all inputs and all coin tapes at a fixed
retry count. Failure includes abort or a missing transcript. -/
theorem small_checked (hr : 23 ≤ r) :
    MatchesAll small_fits (RadixTwo.smallProtocol r) (1202/10^14) :=
  certify_core _ _ (FastMachines.small r) (RadixTwo.small_verified r)
    (RadixTwo.smallBody r) rfl _ (RadixTwo.small_closed hr)

theorem noisy_checked (hr : 23 ≤ r) :
    MatchesAll noisy_fits (RadixTwo.noisyProtocol r) (126/10^13) :=
  certify_core _ _ (FastMachines.noisy r) (RadixTwo.noisy_verified r)
    (RadixTwo.noisyBody r) rfl _ (RadixTwo.noisy_closed hr)

theorem indexed (hr : 23 ≤ r) :
    MatchesAll calendar_fits (RadixTwo.calendarProtocol r) (4391/10^18) :=
  certify_core _ _ (FastMachines.indexed r) (RadixTwo.calendar_verified r)
    (RadixTwo.calendarBody r) rfl _ (RadixTwo.calendar_closed hr)

theorem checked (hr : 23 ≤ r) :
    MatchesAll calendar_fits (Call.machine Call.admissible r) (4391/10^18) :=
  certify_core _ _ (FastMachines.checked r) (Call.verified Call.admissible r)
    (Call.body Call.admissible r) rfl _ (Call.closed Call.self_covers hr)

def select (g : Bool) (r : Nat) : Core calendar :=
  if g then Call.machine Call.admissible r else RadixTwo.calendarProtocol r

theorem all (g : Bool) (hr : 23 ≤ r) :
    MatchesAll calendar_fits (select g r) (4391/10^18) := by
  cases g
  · exact indexed hr
  · exact checked hr

theorem compiled (g : Bool) (r : Nat) : Built calendar_fits (select g r) := by
  cases g
  · exact FastMachines.indexed r
  · exact FastMachines.checked r

theorem reservations (g : Bool) (r : Nat) :
    Entropy.Words (select g r) setupWords (keyWords r) encWords := by
  cases g <;> exact ⟨setup_size,total_size r,enc_size,rfl⟩

theorem valid (g : Bool) (r : Nat) (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool) :
    (wiring calendar_fits F x b).Valid (select g r) := by
  cases g
  · exact Correctness.valid calendar_fits (RadixTwo.calendarBody r) F x b
  · exact Correctness.valid calendar_fits (Call.body Call.admissible r) F x b

#print axioms small_checked
#print axioms noisy_checked
#print axioms indexed
#print axioms checked
#print axioms reservations
end Radix
end

end VerifiedGate

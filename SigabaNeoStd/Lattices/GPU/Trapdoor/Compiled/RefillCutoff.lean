import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCalls
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillKernel

/-!
# The two calls to the 192-bit cutoff in either shape of decision_refill

The cutoff of the upper endpoint is computed first and the cutoff of the
lower endpoint second. Both shapes inline the same code. Only its position
and its registers differ.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 3300000

open PtxSym.Block.Straight
open Cutoff (Call)

/-- The cutoff of the upper endpoint. -/
def upperSite (σ : Shape) : Mac.Site := ⟨σ.pc 1133,σ.reg 933⟩

/-- The cutoff of the lower endpoint. -/
def lowerSite (σ : Shape) : Mac.Site := ⟨σ.pc 2607,σ.reg 2294⟩

theorem upperSite_code (σ : Shape) (base w : ℕ) :
    Cutoff.Code (upperSite σ) (σ.kernel base w).body := by
  cases σ <;>
  · refine ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩
    · profile_refl
    · constructor <;> first | rfl | exact ⟨rfl,rfl⟩

theorem lowerSite_code (σ : Shape) (base w : ℕ) :
    Cutoff.Code (lowerSite σ) (σ.kernel base w).body := by
  cases σ <;>
  · refine ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩
    · profile_refl
    · constructor <;> first | rfl | exact ⟨rfl,rfl⟩

/-- The call for the upper endpoint, whose words are registers 743 to 773, 932 and 782. -/
def upperCall (σ : Shape) : Call :=
  ⟨upperSite σ,σ.pc 1123,
    (fun i => if i = 6 then σ.reg 932 else if i = 7 then σ.reg 782 else σ.reg 743+6*i),
    none,(some (σ.reg 57))⟩

/-- The call for the lower endpoint, whose words are registers 801 down to 796, 802 and 795. -/
def lowerCall (σ : Shape) : Call :=
  ⟨lowerSite σ,σ.pc 2597,
    (fun i => if i = 6 then σ.reg 802 else if i = 7 then σ.reg 795 else σ.reg 801-i),
    none,(some (σ.reg 57))⟩

theorem upperCall_listing (σ : Shape) (base w : ℕ) :
    (upperCall σ).Listing (σ.kernel base w).body := by
  cases σ <;>
  · refine ⟨by decide +kernel,trivial,?_,?_,⟨rfl,rfl⟩,
      upperSite_code _ base w,?_,rfl,⟨rfl,rfl⟩,rfl⟩
    · first | exact (by decide : 57 < 933) | exact (by decide : 58 < 1002)
    · intro i hi
      interval_cases i <;> rfl
    · intro i hi
      interval_cases i <;> rfl

theorem lowerCall_listing (σ : Shape) (base w : ℕ) :
    (lowerCall σ).Listing (σ.kernel base w).body := by
  cases σ <;>
  · refine ⟨by decide +kernel,trivial,?_,?_,⟨rfl,rfl⟩,
      lowerSite_code _ base w,?_,rfl,⟨rfl,rfl⟩,rfl⟩
    · first | exact (by decide : 57 < 2294) | exact (by decide : 58 < 2363)
    · intro i hi
      interval_cases i <;> rfl
    · intro i hi
      interval_cases i <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

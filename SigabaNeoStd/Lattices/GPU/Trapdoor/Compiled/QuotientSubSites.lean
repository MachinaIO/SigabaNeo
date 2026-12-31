import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientSubRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-!
# The three remainder subtractions in white and gadget

White runs instructions 621 to 666, gadget 885 to 930 and 3348 to 3393. All three share one
register layout relative to the register of remainder word 0.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Sub
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- The register of remainder word `i`, given the register `r` of word 0. -/
def word (r : ℕ) : ℕ → ℕ
  | 0 => r
  | 1 => r+15
  | 2 => r+33
  | 3 => r+207
  | 4 => r+55
  | 5 => r+60
  | 6 => r+65
  | _ => r+67

/-- The site whose remainder word 0 is in register `r`. -/
def site (pc r : ℕ) : Site := ⟨pc,r-7,word r,r+208,r+244⟩

def white : Site := site 621 353

theorem white_code : Code white white_kernel.body :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl⟩

def gadgetA : Site := site 885 574

theorem gadgetA_code : Code gadgetA gadget_kernel.body :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl⟩

def gadgetB : Site := site 3348 2784

theorem gadgetB_code : Code gadgetB gadget_kernel.body :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Sub

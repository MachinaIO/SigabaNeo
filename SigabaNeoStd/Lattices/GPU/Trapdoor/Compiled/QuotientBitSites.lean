import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientBitNext
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-!
# The three quotient bit updates in white and gadget
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Bit
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

def white : Site := ⟨667,570,569,348,627,573⟩

theorem white_code : Code white white_kernel.body :=
  ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def gadgetA : Site := ⟨931,791,790,569,848,837⟩

theorem gadgetA_code : Code gadgetA gadget_kernel.body :=
  ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def gadgetB : Site := ⟨3394,3001,3000,2779,3058,3300⟩

theorem gadgetB_code : Code gadgetB gadget_kernel.body :=
  ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Bit

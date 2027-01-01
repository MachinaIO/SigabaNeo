import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientBitNext
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs

/-!
# Quotient bit update in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Bit
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

def white : Site := ⟨667,570,569,348,627,573⟩

theorem white_code : Code white white_kernel.body :=
  ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Bit

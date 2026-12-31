import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefill
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillPos
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillKernel

/-!
# The two compiled texts of decision_refill decode to the specialized kernel

Base two at width 31 fixes the first shape and base three at width 31 the
second. Every other profile of a shape differs from these texts only in
the constants that `kernel` replaces.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

theorem decoded_binary : decodeEntry decision_refillArt = some (kernel 2 31) := by
  rw [binary]
  exact decision_refill_ptx_decoded

theorem decoded_split : decodeEntry decision_refill_posArt = some (kernel 3 31) := by
  rw [ternary]
  exact decision_refill_pos_ptx_decoded

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

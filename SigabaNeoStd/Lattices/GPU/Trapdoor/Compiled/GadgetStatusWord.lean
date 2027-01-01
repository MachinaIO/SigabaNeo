import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AtomicWord

/-!
# The common status word after the profile-dependent output rows
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Status
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params)
open Maximum (Word)

/-- The output allocation up to and including the status word. -/
def outBytes (w : ℕ) := 4*WorkLayout.ap w+4

def status (p : Params) : Word := p.out.maximum 4 (WorkLayout.ap p.width) (.inl rfl)

variable {p : Params}

theorem status_owns (l : Loc) : (status p).owns l ↔ p.out.field 4 (WorkLayout.ap p.width) l :=
  Buffer.maximum_owns l

theorem status_has (m : Mem) (v : ℕ) :
    (status p).Has m v ↔ p.out.initialized m 4 (WorkLayout.ap p.width) v :=
  Buffer.maximum_has m v

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Status

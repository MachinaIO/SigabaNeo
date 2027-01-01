import SigabaNeoStd.GPU.PTX.Block.Symbolic
import SigabaNeoStd.Lattices.GPU.Run.Switching.Values
import SigabaNeoStd.Lattices.GPU.Decode.TableModUpDefs
import SigabaNeoStd.Lattices.GPU.Decode.TableModDownDefs

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


def decoded : Mode → KDecoded
  | .up _ => tableModUp_prog.decoded
  | .down _ => tableModDown_prog.decoded

def symbol : Mode → String
  | .up _ => "lattice_rns_mod_up_64"
  | .down _ => "lattice_rns_mod_down_64"

abbrev code (m : Mode) := (decoded m).body

theorem signature (m : Mode) : Signature (decoded m) (symbol m) 16896 := by
  cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by dsimp [symbol];decide⟩

end SigabaNeo.Lattices.GPU.Switching

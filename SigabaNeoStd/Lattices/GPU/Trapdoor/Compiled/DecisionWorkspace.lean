import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSave

/-!
# The resumable state shared by the first and subsequent decision launches
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Coin, accumulator and bound at the offsets in the CUDA workspace.
The full 352-bit accumulator includes the two words below the interval. -/
structure Workspace (base w : ℕ) (work : Buffer) (m : Mem) (x y : ℕ) (a : Request) : Prop where
  coins : ∀ i < 3, work.initialized m 8 (WorkLayout.coinIndex base w+i) (a.word i)
  sum : ∀ i < 11, work.initialized m 4 (WorkLayout.sumIndex base w+i) (Fixed.word x i)
  bound : ∀ i < 8, work.initialized m 4 (WorkLayout.sumIndex base w+11+i) (Fixed.word y i)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

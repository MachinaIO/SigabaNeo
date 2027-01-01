import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionArgs

/-!
# Loading the four pointer arguments of the first decision
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev Id := Threads 1 1
abbrev Group := Fin (1*1*1)

def launch (key draw work coins : Buffer) (heap : List Alloc) :=
  grid 1 1 [key.addr,draw.addr,work.addr,coins.addr,0] heap

abbrev machine (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) :=
  (launch key draw work coins heap).prog (kernel base w)

theorem readArg (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) (t : Id) {i : ℕ}
    (hi : i < 4) (hd : (bufferAt key draw work coins i).addr < 2^64) :
    Param 1 1 (kernel base w) [key.addr,draw.addr,work.addr,coins.addr,0] heap t
      argsOnly (262144*(i+1)) (bufferAt key draw work coins i).addr := by
  refine decisionPointer (first := true) t hi hd rfl ?_
  interval_cases i <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

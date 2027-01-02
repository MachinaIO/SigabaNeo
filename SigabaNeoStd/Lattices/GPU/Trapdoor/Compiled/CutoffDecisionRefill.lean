import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffReturn
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs

/-! # Inlined cutoff calls in the refinement kernel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 98000
set_option maxHeartbeats 40000000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

def upperCall : Call :=
  ⟨⟨1784,1447⟩,1774,(fun i => if i = 7 then 1307 else 1267+6*i),none,some 62⟩

theorem upper_call : upperCall.Listing decision_refill_kernel.body := by
  refine ⟨by decide +kernel,trivial,(by decide : 62 < 1447),?_,⟨rfl,rfl⟩,
    ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩,?_,rfl,⟨rfl,rfl⟩,rfl⟩
  · intro i hi
    interval_cases i <;> rfl
  · decide +kernel
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩
  · intro i hi
    interval_cases i <;> rfl

def lowerCall : Call :=
  ⟨⟨3259,2809⟩,3249,(fun i => if i = 6 then 1327 else if i = 7 then 1320 else 1326-i),none,some 62⟩

theorem lower_call : lowerCall.Listing decision_refill_kernel.body := by
  refine ⟨by decide +kernel,trivial,(by decide : 62 < 2809),?_,⟨rfl,rfl⟩,
    ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩,?_,rfl,⟨rfl,rfl⟩,rfl⟩
  · intro i hi
    interval_cases i <;> rfl
  · decide +kernel
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩
  · intro i hi
    interval_cases i <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff

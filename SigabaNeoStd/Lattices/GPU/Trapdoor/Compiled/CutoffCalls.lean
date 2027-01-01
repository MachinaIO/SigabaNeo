import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MacWhite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MacDecisionRefill
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffReturn

/-!
# Cutoff calls in white and decision_refill
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 55000
set_option maxHeartbeats 20000000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

def whiteCall : Call :=
  ⟨Mac.white,724,(fun i => 646-i),(some 256),none⟩

theorem white_call : whiteCall.Listing white_kernel.body := by
  refine ⟨by decide +kernel,(by decide : 256 < 650),trivial,?_,rfl,
    Mac.white_cutoff,?_,rfl,rfl,rfl⟩
  · intro i hi
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> rfl

def decisionRefill0Call : Call :=
  ⟨Mac.decisionRefill0,1123,(fun i => if i = 6 then 932 else if i = 7 then 782 else 743+6*i),none,(some 57)⟩

theorem decisionRefill0_call : decisionRefill0Call.Listing decision_refill_kernel.body := by
  refine ⟨by decide +kernel,trivial,(by decide : 57 < 933),?_,⟨rfl,rfl⟩,
    Mac.decisionRefill0_cutoff,?_,rfl,⟨rfl,rfl⟩,rfl⟩
  · intro i hi
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> rfl

def decisionRefill1Call : Call :=
  ⟨Mac.decisionRefill1,2597,(fun i => if i = 6 then 802 else if i = 7 then 795 else 801-i),none,(some 57)⟩

theorem decisionRefill1_call : decisionRefill1Call.Listing decision_refill_kernel.body := by
  refine ⟨by decide +kernel,trivial,(by decide : 57 < 2294),?_,⟨rfl,rfl⟩,
    Mac.decisionRefill1_cutoff,?_,rfl,⟨rfl,rfl⟩,rfl⟩
  · intro i hi
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff

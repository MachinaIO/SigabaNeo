import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordOrder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionFirst
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-!
# Local comparison loops in the sampler entry points
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

def whiteStart : Site := ⟨893,867,12,false,1078,519,520⟩

theorem whiteStart_code : Gate whiteStart white_kernel.body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def whiteDivide : Site := ⟨967,913,12,true,982,519,520⟩

theorem whiteDivide_code : Divide whiteDivide white_kernel.body 1066 :=
  ⟨⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def whiteCoin : Site := ⟨2577,2350,6,true,2592,358,522⟩

theorem whiteCoin_code : Order whiteCoin white_kernel.body 1 0 :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

def gadgetStart : Site := ⟨1516,1392,12,false,1701,1044,1045⟩

theorem gadgetStart_code : Gate gadgetStart gadget_kernel.body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def gadgetDivide : Site := ⟨1590,1438,12,true,1605,1044,1045⟩

theorem gadgetDivide_code : Divide gadgetDivide gadget_kernel.body 1689 :=
  ⟨⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def gadgetCoin : Site := ⟨3202,2875,6,true,3217,883,1047⟩

theorem gadgetCoin_code : Order gadgetCoin gadget_kernel.body 1 0 :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

def firstStart : Site := ⟨1047,891,8,false,1072,7,8⟩

theorem firstStart_code : Gate firstStart decision_first_kernel.body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def refillStart : Site := ⟨1595,1310,8,false,1625,6,7⟩

theorem refillStart_code : Gate refillStart decision_refill_kernel.body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def refillUpper : Site := ⟨3229,2796,6,false,3244,8,9⟩

theorem refillUpper_code : Code refillUpper decision_refill_kernel.body :=
  ⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def refillLower : Site := ⟨4704,4158,6,false,4718,8,10⟩

theorem refillLower_code : Code refillLower decision_refill_kernel.body :=
  ⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex

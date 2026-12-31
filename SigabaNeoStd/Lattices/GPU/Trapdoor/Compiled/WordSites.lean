import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordOrder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs

/-!
# The twelve local comparison loops in white, gadget and decision_refill
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

def whiteStart : Site := ⟨549,550,8,false,691,346,347⟩

theorem whiteStart_code : Gate whiteStart white_kernel.body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def whiteDivide : Site := ⟨604,585,8,true,619,346,347⟩

theorem whiteDivide_code : Divide whiteDivide white_kernel.body 679 :=
  ⟨⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def whiteCoin : Site := ⟨2190,2006,6,true,2205,350,349⟩

theorem whiteCoin_code : Order whiteCoin white_kernel.body 1 0 :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

def gadgetStartA : Site := ⟨813,771,8,false,955,567,568⟩

theorem gadgetStartA_code : Gate gadgetStartA gadget_kernel.body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def gadgetDivideA : Site := ⟨868,806,8,true,883,567,568⟩

theorem gadgetDivideA_code : Divide gadgetDivideA gadget_kernel.body 943 :=
  ⟨⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def gadgetCoinA : Site := ⟨2456,2227,6,true,2471,571,570⟩

theorem gadgetCoinA_code : Order gadgetCoinA gadget_kernel.body 1 0 :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

def gadgetStartB : Site := ⟨3276,2981,8,false,3418,2777,2778⟩

theorem gadgetStartB_code : Gate gadgetStartB gadget_kernel.body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def gadgetDivideB : Site := ⟨3331,3016,8,true,3346,2777,2778⟩

theorem gadgetDivideB_code : Divide gadgetDivideB gadget_kernel.body 3406 :=
  ⟨⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def gadgetCoinB : Site := ⟨4919,4437,6,true,4934,2781,2780⟩

theorem gadgetCoinB_code : Order gadgetCoinB gadget_kernel.body 1 0 :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

def refillStart : Site := ⟨933,785,8,false,963,4,5⟩

theorem refillStart_code : Gate refillStart decision_refill_kernel.body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def refillLow : Site := ⟨2578,2282,6,false,2593,6,7⟩

theorem refillLow_code : Code refillLow decision_refill_kernel.body :=
  ⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def refillHigh : Site := ⟨4052,3643,6,false,4066,6,8⟩

theorem refillHigh_code : Code refillHigh decision_refill_kernel.body :=
  ⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordOrder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs

/-!
# Local comparison loops in white and decision_refill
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

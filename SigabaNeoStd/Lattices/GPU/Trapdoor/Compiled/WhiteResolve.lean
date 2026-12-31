import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteListing
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarResolveSites

/-!
# The exact comparison of white at every radix

The inlined `resolve` and `cutoff` occupy instructions 176 to 2219. The
radix changes one instruction of that range: the width `S = 2^(22+sh)` in
the constant denominator `{1,1,S}`. This file checks the instructions of
every shared site against `listing sh w`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Exact
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Scalar
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

variable (sh w : ℕ)

/-- PCs 176 to 242, ending at the product at 243. -/
def arguments : Arguments.Site :=
  ⟨176,165,Arguments.pick [.reg 39,.reg 38,.reg 40,.reg 50,.imm 0,.imm 1,.imm 1,
    .imm (2^(22+sh)),.reg 162,.reg 163,.reg 164],none,786432⟩

theorem arguments_code : Arguments.Code (arguments sh) (listing sh w) := rfl

theorem arguments_valid : (arguments sh).Valid :=
  ⟨of_decide_eq_true rfl,fun _ h => (by cases h),of_decide_eq_true rfl⟩

theorem arithmetic_code : Arithmetic.Code Arithmetic.white (listing sh w) := rfl

theorem coin_code : Coin.Code Coin.white (listing sh w) := rfl

theorem flag_code : Flag.Code Flag.white (listing sh w) :=
  ⟨rfl,fun i hi => by interval_cases i; rfl,rfl,rfl,rfl⟩

theorem ballot_code : Flag.whiteBallot.Code (listing sh w) :=
  ⟨by decide,rfl,rfl,rfl,rfl⟩

theorem bit_code : Bit.Code Bit.white (listing sh w) :=
  ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl⟩

theorem exit_code : Exit.Code Shift.white (listing sh w) := rfl

theorem init_code : Init.Code Shift.white (listing sh w) := ⟨by decide,rfl,rfl⟩

theorem normalize_code : Normalize.Code Normalize.white (listing sh w) := rfl

theorem shift_code : Shift.Code Shift.white (listing sh w) := rfl

theorem sub_code : Sub.Code Sub.white (listing sh w) :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl⟩

theorem start_code : Lex.Gate Lex.whiteStart (listing sh w) :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem divide_code : Lex.Divide Lex.whiteDivide (listing sh w) 679 :=
  ⟨⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem order_code : Lex.Order Lex.whiteCoin (listing sh w) 1 0 :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem round_code : Round.Code Shift.white (listing sh w) :=
  ⟨shift_code sh w,divide_code sh w,
    Round.subCode (sub_code sh w) rfl rfl rfl rfl (by decide),bit_code sh w⟩

theorem gate_code : Gate.Code Gate.white (listing sh w) :=
  ⟨init_code sh w,normalize_code sh w,start_code sh w,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem result_code : Result.Code Gate.white (listing sh w) :=
  ⟨round_code sh w,exit_code sh w,by decide⟩

theorem numerator_code : Numerator.Code Numerator.white (listing sh w) :=
  ⟨rfl,gate_code sh w⟩

theorem cutoff_code : Cutoff.Code Mac.white (listing sh w) := by
  refine ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩
  · rfl
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩

theorem call_listing : Cutoff.whiteCall.Listing (listing sh w) := by
  refine ⟨?_,(by decide : 256 < 650),trivial,?_,rfl,cutoff_code sh w,?_,rfl,rfl,rfl⟩
  · decide +kernel
  · intro i hi
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> rfl

theorem depot_in : Depot.white.In (model sh w) := by
  have vs : ((model sh w).vars 0).vars.filter (·.space == .local) =
      [⟨"__local_depot1",.local,786432,144,4,[]⟩] := rfl
  refine ⟨by decide,?_⟩
  intro c t al n hn ha hu
  simp [Vars.locate,vs,Depot.white,ha,hu,show 786432+n < 786432+144 by omega]

theorem compare_code : Compare.Code Compare.white (model sh w) :=
  ⟨coin_code sh w,Coin.white_after,order_code sh w,depot_in sh w,rfl,rfl,rfl,rfl,rfl⟩

/-- The three blocks of the exact comparison. -/
def site : Resolve.Site := ⟨arguments sh,Numerator.white,Compare.white⟩

theorem code : Resolve.Code (site sh) (model sh w) := by
  refine ⟨?_,arguments_valid sh,arguments_code sh w,arithmetic_code sh w,
    numerator_code sh w,result_code sh w,call_listing sh w,compare_code sh w⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun i hi => by interval_cases i <;> rfl,of_decide_eq_true rfl,
    rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Exact

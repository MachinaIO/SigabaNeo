import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarResolveSites

/-!
# Exact comparison in the common gadget draw

The three factors, including the selected width, are already in registers.
Consequently the entire resolver has the same instruction sequence for
every supported pair of radix and width. The caller supplies the live
registers below 455 and restores the tape cursor after the call.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Exact
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 180000
set_option maxHeartbeats 30000000

open Scalar
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

def arguments : Arguments.Site :=
  ⟨559,487,Arguments.pick [.reg 279,.reg 294,.reg 293,.reg 335,.reg 336,.reg 468,
    .reg 465,.reg 466,.reg 474,.reg 480,.reg 486],some 145,1572864⟩

def arithmetic : Arithmetic.Site := ⟨627,575⟩
def start : Lex.Site := ⟨933,872,8,false,1075,668,669⟩
def divide : Lex.Site := ⟨988,907,8,true,1003,668,669⟩
def order : Lex.Site := ⟨2576,2328,6,true,2591,672,671⟩
def normalize : Normalize.Site := ⟨797,668,by decide⟩
def shift : Shift.Site := ⟨957,668⟩
def sub : Sub.Site := Sub.site 1005 675
def bit : Bit.Site := ⟨1051,892,891,670,949,957⟩
def gate : Gate.Site := ⟨shift,normalize,start⟩
def numerator : Numerator.Site := ⟨arithmetic,start⟩
def cutoff : Mac.Site := ⟨1118,972⟩
def call : Cutoff.Call := ⟨cutoff,1108,(fun i => 968-i),some 578,some 145⟩
def depot : Depot.Frame := ⟨"__local_depot1",1572864⟩
def coin : Coin.Site := ⟨2557,579⟩
def compare : Compare.Site := ⟨coin,order,call,depot⟩
def flag : Flag.Site := ⟨2591,2331,2339,567,455,some 145⟩
def shuffle : Flag.Shuffle := ⟨2605,455,2341,some (142,459)⟩

variable (base w : ℕ)

theorem arguments_code : Arguments.Code arguments (kernel base w).body := rfl

theorem arguments_valid : arguments.Valid :=
  ⟨by decide,fun _ h => Option.some.inj h ▸ by decide,by decide⟩

theorem arithmetic_code : Arithmetic.Code arithmetic (kernel base w).body := rfl

theorem coin_code : Coin.Code coin (kernel base w).body := rfl

theorem flag_code : Flag.Code flag (kernel base w).body :=
  ⟨rfl,fun i hi => by interval_cases i; rfl,rfl,⟨rfl,rfl⟩,rfl⟩

theorem flag_wf : flag.Wf := ⟨by decide,by decide,(by decide : 145 < 455)⟩

theorem shuffle_code : shuffle.Code (kernel base w).body :=
  ⟨rfl,rfl,rfl,by decide,by decide⟩

theorem bit_code : Bit.Code bit (kernel base w).body :=
  ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl⟩

theorem exit_code : Exit.Code shift (kernel base w).body := rfl

theorem init_code : Init.Code shift (kernel base w).body := ⟨by decide,rfl,rfl⟩

theorem normalize_code : Normalize.Code normalize (kernel base w).body := rfl

theorem shift_code : Shift.Code shift (kernel base w).body := rfl

theorem sub_code : Sub.Code sub (kernel base w).body :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl,
    fun k hk => by interval_cases k <;> rfl,fun k hk => by interval_cases k <;> rfl⟩

theorem start_code : Lex.Gate start (kernel base w).body :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem divide_code : Lex.Divide divide (kernel base w).body 1063 :=
  ⟨⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem order_code : Lex.Order order (kernel base w).body 1 0 :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem round_code : Round.Code shift (kernel base w).body :=
  ⟨shift_code base w,divide_code base w,
    Round.subCode (sub_code base w) rfl rfl rfl rfl (by decide),bit_code base w⟩

theorem gate_code : Gate.Code gate (kernel base w).body :=
  ⟨init_code base w,normalize_code base w,start_code base w,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem result_code : Result.Code gate (kernel base w).body :=
  ⟨round_code base w,exit_code base w,by decide⟩

theorem numerator_code : Numerator.Code numerator (kernel base w).body :=
  ⟨rfl,gate_code base w⟩

theorem cutoff_code : Cutoff.Code cutoff (kernel base w).body := by
  refine ⟨?_,⟨rfl,rfl,rfl⟩,?_⟩
  · rfl
  · constructor <;> first | rfl | exact ⟨rfl,rfl⟩

theorem call_listing : call.Listing (kernel base w).body := by
  refine ⟨by decide +kernel,(by decide : 578 < 972),(by decide : 145 < 972),?_,⟨rfl,rfl⟩,
    cutoff_code base w,?_,rfl,⟨rfl,rfl⟩,rfl⟩
  · intro i hi
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> rfl

theorem depot_in : depot.In (kernel base w) := by
  have vs : ((kernel base w).vars 0).vars.filter (·.space == .local) =
      [⟨"__local_depot1",.local,1572864,144,4,[]⟩] := rfl
  refine ⟨by decide,?_⟩
  intro c t al n hn ha hu
  simp [Vars.locate,vs,depot,ha,hu,show 1572864+n < 1572864+144 by omega]

theorem compare_code : Compare.Code compare (kernel base w) :=
  ⟨coin_code base w,⟨rfl,rfl⟩,order_code base w,depot_in base w,rfl,rfl,rfl,rfl,rfl⟩

def site : Resolve.Site := ⟨arguments,numerator,compare⟩

theorem code : Resolve.Code site (kernel base w) := by
  refine ⟨?_,arguments_valid,arguments_code base w,arithmetic_code base w,
    numerator_code base w,result_code base w,call_listing base w,compare_code base w⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun i hi => by interval_cases i <;> rfl,by decide,rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Exact

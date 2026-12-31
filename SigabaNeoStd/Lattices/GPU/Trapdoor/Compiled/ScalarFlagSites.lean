import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarFlag
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSites

/-!
# The three compiled exits of the coin comparison in white and gadget

Each certificate compares every decoded instruction of a site with the
shared program. A site starts where the strict comparison of the coin with
the threshold leaves its 0/1 result and ends at the warp instruction that
consumes the decision. The quick decision joins at the merge point with
the flag register already set.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Flag
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Choice

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-! ## White -/

/-- PCs 2205 to 2216 of `white_kernel`, ending at the merge point 2217. -/
def white : Site := ⟨2205,2009,2017,245,153,none⟩

theorem white_code : Code white white_kernel.body :=
  ⟨rfl,fun i hi => by interval_cases i; rfl,rfl,rfl,rfl⟩

theorem white_wf : white.Wf := ⟨by decide,by decide,trivial⟩

/-- PCs 2217 to 2219 of `white_kernel`, ending at the ballot at 2220. -/
def whiteBallot : Ballot := ⟨2217,153,2019⟩

theorem whiteBallot_code : whiteBallot.Code white_kernel.body :=
  ⟨by decide,rfl,rfl,rfl,rfl⟩

/-- The result register, the 16-bit copy, the returned bytes, their copies,
the packed value, the flag, the two predicates, the mask and the PCs. -/
theorem white_registers :
    white.res = 2009 ∧ white.tmp = 2017 ∧
    (List.range 4).map white.ret = [249,250,251,252] ∧
    (List.range 4).map white.val = [245,246,247,248] ∧
    white.acc = 2018 ∧ white.flag = 153 ∧ white.cc = none ∧
    whiteBallot.reject = 2019 ∧ whiteBallot.accept = 2020 ∧ whiteBallot.mask = 2021 ∧
    whiteBallot.votes = 2022 ∧
    white.pc = 2205 ∧ white.join = 2217 ∧ whiteBallot.pc = 2217 ∧ whiteBallot.stop = 2220 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The block starts where the comparison leaves its result. -/
theorem white_previous : white.pc = Lex.whiteCoin.equal ∧ white.res = Lex.whiteCoin.base+3 :=
  ⟨rfl,rfl⟩

/-- The quick decision of white branches to the merge point. Its flag is
selected between one and zero just before. -/
theorem white_quick :
    white_kernel.body[163]? = some (none,.alu .selp 153 [.imm 1,.imm 0,.reg 152]) ∧
    white_kernel.body[164]? = some (some (151,true),.bra 2217) := ⟨rfl,rfl⟩

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s y z : Thread} {H : Thread → Prop} {b : Bool}

/-- White from PC 2205 to the ballot at PC 2220. -/
theorem white_exit (hc : (P.env t).code = white_kernel.body)
    (safe : s.fault = false) (line : s.pc = 2205) (res : s.regs 2009 = some b.toNat) :
    ∃ y z, Prefix P t R M N white_kernel.body s 2220 z ∧ Packed white b s y ∧
      whiteBallot.Ready b y z :=
  Ballot.exit white_code white_wf rfl whiteBallot_code rfl rfl hc safe line res

/-- The quick decision of white from PC 2217 to the ballot at PC 2220. -/
theorem white_merge (hc : (P.env t).code = white_kernel.body)
    (safe : y.fault = false) (line : y.pc = 2217) (flag : y.regs 153 = some b.toNat) :
    ∃ z, Prefix P t R M N white_kernel.body y 2220 z ∧ whiteBallot.Ready b y z :=
  Ballot.run whiteBallot_code hc safe line flag

/-! ## The first copy in gadget -/

/-- PCs 2471 to 2483 of `gadget_kernel`, ending at the merge point 2484. -/
def gadgetA : Site := ⟨2471,2230,2238,466,362,some 40⟩

theorem gadgetA_code : Code gadgetA gadget_kernel.body :=
  ⟨rfl,fun i hi => by interval_cases i; rfl,rfl,⟨rfl,rfl⟩,rfl⟩

theorem gadgetA_wf : gadgetA.Wf := ⟨by decide,by decide,(by decide : 40 < 362)⟩

/-- PC 2484 of `gadget_kernel`, ending at the shuffle at 2485. -/
def gadgetShuffleA : Shuffle := ⟨2484,362,2240,none⟩

theorem gadgetShuffleA_code : gadgetShuffleA.Code gadget_kernel.body := ⟨rfl,trivial⟩

theorem gadgetA_registers :
    gadgetA.res = 2230 ∧ gadgetA.tmp = 2238 ∧
    (List.range 4).map gadgetA.ret = [470,471,472,473] ∧
    (List.range 4).map gadgetA.val = [466,467,468,469] ∧
    gadgetA.acc = 2239 ∧ gadgetA.flag = 362 ∧ gadgetA.cc = some 40 ∧
    gadgetShuffleA.operand = 2240 ∧ gadgetShuffleA.side = none ∧
    gadgetA.pc = 2471 ∧ gadgetA.join = 2484 ∧ gadgetShuffleA.enter = 2484 ∧
    gadgetShuffleA.pc = 2484 ∧ gadgetShuffleA.stop = 2485 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetA_previous :
    gadgetA.pc = Lex.gadgetCoinA.equal ∧ gadgetA.res = Lex.gadgetCoinA.base+3 := ⟨rfl,rfl⟩

/-- Both quick decisions branch to the merge point with the flag selected
between one and zero. -/
theorem gadgetA_quick :
    gadget_kernel.body[411]? = some (none,.alu .selp 362 [.imm 1,.imm 0,.reg 361]) ∧
    gadget_kernel.body[415]? = some (some (365,true),.bra 2484) ∧
    gadget_kernel.body[420]? = some (some (367,true),.bra 2484) := ⟨rfl,rfl,rfl⟩

/-- The shuffle reads the operand as its value. -/
theorem gadgetA_next : gadget_kernel.body[2485]? =
    some (none,.shfl .idx 2241 2242 (.reg 2240) (.reg 350) (.reg 355) (.reg 190)) := rfl

/-- Gadget from PC 2471 to the shuffle at PC 2485. -/
theorem gadgetA_exit (hc : (P.env t).code = gadget_kernel.body)
    (safe : s.fault = false) (line : s.pc = 2471) (res : s.regs 2230 = some b.toNat)
    (rest : ∀ y z, Packed gadgetA b s y → gadgetShuffleA.Left b y z →
      Path P t R M N H z blank) :
    Path P t R M N H s blank :=
  Shuffle.exit gadgetA_code gadgetA_wf gadgetShuffleA_code rfl rfl hc safe line res
    (fun _ e => by cases e) rest

/-- The quick decision from PC 2484 to the shuffle at PC 2485. -/
theorem gadgetA_merge (hc : (P.env t).code = gadget_kernel.body)
    (safe : y.fault = false) (line : y.pc = 2484) (flag : y.regs 362 = some b.toNat) :
    ∃ z, Prefix P t R M N gadget_kernel.body y 2485 z ∧ gadgetShuffleA.Ready b y z :=
  Shuffle.run gadgetShuffleA_code hc safe line flag

/-! ## The second copy in gadget -/

/-- PCs 4934 to 4946 of `gadget_kernel`, ending at the register move at 4947. -/
def gadgetB : Site := ⟨4934,4440,4448,2676,2570,some 40⟩

theorem gadgetB_code : Code gadgetB gadget_kernel.body :=
  ⟨rfl,fun i hi => by interval_cases i; rfl,rfl,⟨rfl,rfl⟩,rfl⟩

theorem gadgetB_wf : gadgetB.Wf := ⟨by decide,by decide,(by decide : 40 < 2570)⟩

/-- PCs 4947 and 4948 of `gadget_kernel`, ending at the shuffle at 4949.
The move `r193 := r2574` precedes the merge point 4948. -/
def gadgetShuffleB : Shuffle := ⟨4948,2570,4450,some (193,2574)⟩

theorem gadgetShuffleB_code : gadgetShuffleB.Code gadget_kernel.body :=
  ⟨rfl,rfl,rfl,by decide,by decide⟩

theorem gadgetB_registers :
    gadgetB.res = 4440 ∧ gadgetB.tmp = 4448 ∧
    (List.range 4).map gadgetB.ret = [2680,2681,2682,2683] ∧
    (List.range 4).map gadgetB.val = [2676,2677,2678,2679] ∧
    gadgetB.acc = 4449 ∧ gadgetB.flag = 2570 ∧ gadgetB.cc = some 40 ∧
    gadgetShuffleB.operand = 4450 ∧ gadgetShuffleB.side = some (193,2574) ∧
    gadgetB.pc = 4934 ∧ gadgetB.join = 4947 ∧ gadgetShuffleB.enter = 4947 ∧
    gadgetShuffleB.pc = 4948 ∧ gadgetShuffleB.stop = 4949 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetB_previous :
    gadgetB.pc = Lex.gadgetCoinB.equal ∧ gadgetB.res = Lex.gadgetCoinB.base+3 := ⟨rfl,rfl⟩

/-- Both quick decisions set `r193` themselves and branch past the move. -/
theorem gadgetB_quick :
    gadget_kernel.body[2869]? = some (none,.alu .selp 2570 [.imm 1,.imm 0,.reg 2569]) ∧
    gadget_kernel.body[2872]? = some (none,.alu .mov 193 [.reg 2560]) ∧
    gadget_kernel.body[2873]? = some (some (2573,true),.bra 4948) ∧
    gadget_kernel.body[2881]? = some (none,.alu .mov 193 [.reg 2574]) ∧
    gadget_kernel.body[2882]? = some (some (2576,true),.bra 4948) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetB_next : gadget_kernel.body[4949]? =
    some (none,.shfl .idx 4451 4452 (.reg 4450) (.reg 2558) (.reg 2563) (.reg 190)) := rfl

/-- Gadget from PC 4934 to the shuffle at PC 4949, where `r193` holds the
value `x` of `r2574`. -/
theorem gadgetB_exit {x : ℕ} (hc : (P.env t).code = gadget_kernel.body)
    (safe : s.fault = false) (line : s.pc = 4934) (res : s.regs 4440 = some b.toNat)
    (source : s.regs 2574 = some x)
    (rest : ∀ y z, Packed gadgetB b s y → gadgetShuffleB.Left b y z →
      z.regs 193 = some x → Path P t R M N H z blank) :
    Path P t R M N H s blank := by
  have kept : gadgetB.Kept 2574 :=
    ⟨by decide,.inl (by decide),by decide,by decide,by decide⟩
  refine Shuffle.exit gadgetB_code gadgetB_wf gadgetShuffleB_code rfl rfl hc safe line res
    (fun d e => ?_) fun y z packed left => rest y z packed left ?_
  · cases e
    exact ⟨kept,x,source⟩
  · exact (left.moved (193,2574) rfl).trans ((packed.keep _ kept).trans source)

/-- The quick decision from PC 4948 to the shuffle at PC 4949. -/
theorem gadgetB_merge (hc : (P.env t).code = gadget_kernel.body)
    (safe : y.fault = false) (line : y.pc = 4948) (flag : y.regs 2570 = some b.toNat) :
    ∃ z, Prefix P t R M N gadget_kernel.body y 4949 z ∧ gadgetShuffleB.Ready b y z :=
  Shuffle.run gadgetShuffleB_code hc safe line flag

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Flag

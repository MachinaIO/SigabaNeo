import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarFlag
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSites

/-!
# Control flow after the coin comparison in the white sampler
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

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Flag

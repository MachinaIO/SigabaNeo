import ExpLUT.Machine

/-! Decoded scalar gate program. The final extra exit is inserted by the front end. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def source := include_str "../gate.ptx"

def code : ExpLUT.Code :=
  [(none, .ld .weak (.sp .param) 8 [0] (.imm 262144)),
   (none, .ld .weak (.sp .param) 4 [1] (.imm 524288)),
   (none, .ld .weak (.sp .param) 4 [2] (.imm 786432)),
   (none, .ld .weak (.sp .param) 4 [3] (.imm 1048576)),
   (none, .ld .weak (.sp .param) 8 [4] (.imm 1310720)),
   (none, .ld .weak (.sp .param) 8 [5] (.imm 1572864)),
   (none, .alu (.setp .eq 32 false) 6 [.reg 1,.imm 0]),
   (none, .alu .selp 7 [.reg 4,.reg 5,.reg 6]),
   (none, .alu (.madLo 32) 8 [.reg 2,.imm 3,.reg 3]),
   (none, .alu (.mulLo 32) 9 [.reg 8,.imm 6]),
   (none, .alu (.shr 64 false) 10 [.reg 7,.reg 9]),
   (none, .alu (.and 64) 11 [.reg 10,.imm 63]),
   (none, .st .weak (.sp .global) 8 (.disp 0 64 0) [.reg 11]),
   (none, .exit), (none, .exit)]

def parameter (name : String) (index width : Nat) : Var :=
  ⟨name,.param,262144*(index+1),width,width,[]⟩

def params := [parameter "result_ptr" 0 8, parameter "accumulator" 1 4,
    parameter "symbol" 2 4, parameter "cell" 3 4,
    parameter "table0" 4 8, parameter "table1" 5 8]

def kernel : KDecoded :=
  { body := code, sregs := [], V := ⟨params⟩, ext := none, dirs := [],
    peers := false, paired := false, warned := {} }

def alu (a x y l h : Nat) :=
  let p := AluOp.apply (.setp .eq 32 false) [a,0]
  let t := AluOp.apply .selp [l,h,p]
  let j := AluOp.apply (.madLo 32) [x,3,y]
  let i := AluOp.apply (.mulLo 32) [j,6]
  let u := AluOp.apply (.shr 64 false) [t,i]
  AluOp.apply (.and 64) [u,63]

structure Packet where
  acc : Nat
  sym : Nat
  cell : Nat
  lower : Nat
  upper : Nat
  deriving Repr, DecidableEq

def Packet.Valid (p : Packet) : Prop :=
  p.acc < 2 ∧ p.sym < 3 ∧ p.cell < 3 ∧ p.lower < 2^54 ∧ p.upper < 2^54

def Packet.answer (p : Packet) := alu p.acc p.sym p.cell p.lower p.upper

def Packet.args (p : Packet) (addr : Nat) :=
  [addr,p.acc,p.sym,p.cell,p.lower,p.upper]

end VerifiedGate

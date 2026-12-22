import VerifiedGate.Steps
import VerifiedGate.Encoding
import Proofs.Kit.Kit

/-! A witness for the entire decoded program, including the unique store and exit. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem layout : kernel.Is code [] params := by
  decide +kernel

theorem fields {q : Var} {i : Nat} (hq : kernel.params[i]? = some q) :
    kernel.bytes q.size q.size q.base = some (fieldBytes q) := by
  have hm := List.mem_of_getElem? hq
  rw [layout.params] at hm
  simpa [fieldBytes, Var.locs] using layout.bytes q hm

theorem pointer (a : Address) : ofInt 64 (↑a.val + 0) = a.val := by
  have ha := addr_lt a
  have he : (↑a.val : Int) < 2^64 := by exact_mod_cast ha
  unfold ofInt
  rw [Int.add_zero,Int.emod_eq_of_lt (by omega) he,Int.toNat_natCast]

def receipts (p : Packet) : List Receipt :=
  List.replicate 12 none ++ [some (outputBytes,p.answer),none]

theorem trace (a : Address) (p : Packet) (hp : p.Valid) (c t : Nat) :
    Track a p c t ((launch a p).env kernel c t).start (receipts p) := by
  have small : p.answer < 2^64 := by rw [answer _ hp]; omega
  let flag := AluOp.apply (.setp .eq 32 false) [p.acc,0]
  let table := AluOp.apply .selp [p.lower,p.upper,flag]
  let digit := AluOp.apply (.madLo 32) [p.sym,3,p.cell]
  let offset := AluOp.apply (.mulLo 32) [digit,6]
  let selected := AluOp.apply (.shr 64 false) [table,offset]
  unfold receipts
  rw [← Nat.mod_eq_of_lt small]
  refine load hp 0 (parameter "result_ptr" 0 8) rfl (by decide)
    (fields (i := 0) rfl) rfl rfl ?_
  refine load hp 1 (parameter "accumulator" 1 4) rfl (by decide)
    (fields (i := 1) rfl) rfl rfl ?_
  refine load hp 2 (parameter "symbol" 2 4) rfl (by decide)
    (fields (i := 2) rfl) rfl rfl ?_
  refine load hp 3 (parameter "cell" 3 4) rfl (by decide)
    (fields (i := 3) rfl) rfl rfl ?_
  refine load hp 4 (parameter "table0" 4 8) rfl (by decide)
    (fields (i := 4) rfl) rfl rfl ?_
  refine load hp 5 (parameter "table1" 5 8) rfl (by decide)
    (fields (i := 5) rfl) rfl rfl ?_
  refine compute (.setp .eq 32 false) 6 [.reg 1,.imm 0] [p.acc,0] rfl rfl rfl rfl rfl ?_
  refine compute .selp 7 [.reg 4,.reg 5,.reg 6] [p.lower,p.upper,flag] rfl rfl rfl rfl rfl ?_
  refine compute (.madLo 32) 8 [.reg 2,.imm 3,.reg 3] [p.sym,3,p.cell] rfl rfl rfl rfl rfl ?_
  refine compute (.mulLo 32) 9 [.reg 8,.imm 6] [digit,6] rfl rfl rfl rfl rfl ?_
  refine compute (.shr 64 false) 10 [.reg 7,.reg 9] [table,offset] rfl rfl rfl rfl rfl ?_
  refine compute (.and 64) 11 [.reg 10,.imm 63] [selected,63] rfl rfl rfl rfl rfl ?_
  refine store (.disp 0 64 0) (.reg 11) p.answer rfl rfl ?_ rfl (quit rfl rfl)
  exact congrArg some (pointer a)

#print axioms layout
#print axioms trace

end VerifiedGate

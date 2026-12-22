import ExpLUT.ProductTowers
import ExpLUT.DigitIndex

/-! The peMul tail starts at the fall-through of the last reduction step. Its two schedules place the frequency accumulator in registers or in a private array. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulTail
open ProductNTT
open Switch (Tower unroll Gives)


open Switch (depot words bytes)

def beginPC (L : Nat) := if L = 4 then 3102 else 3077
def clearPC (L : Nat) := if L = 4 then 3233 else 3079
def invPC (L : Nat) := if L = 4 then 3243 else 3088
def source (L : Nat) := if L = 4 then 1024 else 1904
def span (L : Nat) := 6*L*(3*L)*bytes L
def c (L : Nat) : ProductNTT.Spec := ⟨L,true⟩
def temp (L : Nat) := if L = 4 then 2875 else 2298
def count (L : Nat) := if L = 4 then 2877 else 2299
def ctr (L : Nat) := count L+1
def flag (L : Nat) := if L = 4 then 3672 else 3093
def work (L : Nat) := if L = 4 then 13 else 15
def rowR (L : Nat) := if L = 4 then 109 else 49
def digitR (L : Nat) := rowR L + 1
def src (L : Nat) := (c L).reg .src
def dst (L : Nat) := (c L).reg .dst
def qreg (L : Nat) := (c L).reg .q
def norm (L : Nat) := (c L).reg .norm
def root (L : Nat) := (c L).reg .root
def localBase (L : Nat) := if L = 4 then 3673 else 3102
def dest (L : Nat) := if L = 4 then 3821 else 3338
def loadR (L : Nat) := if L = 4 then 3688 else 3109
def spill (i : Nat) : Code :=
  [(none,.st .weak (.sp .local) 8 (.disp 2876 64 (8*i)) [.reg (if i < 64 then 42+i else 2877)])]
def lead (L : Nat) : Code :=
  [(none,.alu (.add 64) (temp L) [.reg 3,.imm 0])] ++
  (if L = 4 then [(none,.alu (.add 64) 2876 [.reg 3,.imm 1024])] else []) ++
  [(none,.alu .mov (count L) [.imm 0])] ++ (if L = 4 then unroll spill 0 128 else [])
def wipe (L : Nat) : Code := [
  (none,.alu .mov (ctr L) [.imm 0]),
  (none,.st .weak (.sp .local) 4 (.disp (temp L) 64 0) [.reg (ctr L),.reg (ctr L)]),
  (none,.alu (.add 64) (temp L) [.reg (temp L),.imm 8]),
  (none,.alu (.add 64) (count L) [.reg (count L),.imm 1]),
  (none,.alu (.setp .lt 64 false) (ctr L+1) [.reg (count L),.imm (words L)]),
  (some (ctr L+1,true),.bra (clearPC L))]
def setup (L : Nat) : Code :=
  [(none,.alu (.add 64) (dst L) [.reg 3,.imm 0])] ++
  (if L=4 then [(none,.alu (.add 64) (src L) [.reg 3,.imm 1024])] else []) ++
  [(none,.alu .mov (norm L) [.reg (root L)]),(none,.alu .mov (qreg L) [.reg (root L)])]
def advance (L : Nat) : Code := [
  (none,.alu (.add 64) (qreg L) [.reg (qreg L),.imm 8]),
  (none,.alu (.add 64) (norm L) [.reg (norm L),.imm 16]),
  (none,.alu (.add 64) (src L) [.reg (src L),.imm 128]),
  (none,.alu (.add 64) (dst L) [.reg (dst L),.imm 128]),
  (none,.alu (.add 32) (ctr L) [.reg (ctr L),.imm 1]),
  (none,.alu (.setp .lt 32 false) (flag L) [.reg (ctr L),.imm L]),
  (none,.alu .mov (root L) [.reg (c L).next]),
  (some (flag L,true),.bra (invPC L))]
def divide (r x m k : Nat) : Code := [
  (none,.alu (.mulHi 32 true) r [.reg x,.imm m]),
  (none,.alu (.shr 32 false) (r+1) [.reg r,.imm 31]),
  (none,.alu (.shr 32 true) (r+2) [.reg r,.imm k]),
  (none,.alu (.add 32) (r+3) [.reg (r+2),.reg (r+1)])]
def tid (r : Nat) : Code := [
  (none,.alu .mov r [.reg 2]),(none,.alu .mov (r+1) [.reg 0]),(none,.alu .mov (r+2) [.reg 1]),
  (none,.alu (.madLo 32) (r+3) [.reg (r+2),.reg (r+1),.reg r])]
def column (L : Nat) : Code :=
  let r := loadR L - 6
  let x := if L = 4 then 3681 else 3101
  let base : Code := [(none,.alu (.add 64) (localBase L) [.reg 3,.imm 0])]
  let first := if L = 4 then 3674 else 3094
  (if L = 4 then base else []) ++ tid first ++
  divide (first+4) (first+3) (Digit.magic L) (Digit.shift L) ++
  (if L = 4 then [] else base) ++
  divide r x (Digit.magic L) (Digit.shift L+1) ++
  [(none,.alu (.mulLo 32) (r+4) [.reg (r+3),.imm (6*L)]),
   (none,.alu (.sub 32) (r+5) [.reg x,.reg (r+4)])]
def grab (L i : Nat) : Code :=
  [(none,.ld .weak (.sp .local) 8 [loadR L+i] (.disp (localBase L) 64 (8*i)))]
def target (L : Nat) : Code :=
  let r := dest L - 5
  [(none,.alu (.mulLo 64) r [.reg (rowR L),.imm (span L)]),
   (none,.alu (.add 64) (r+1) [.reg (work L),.reg r]),
   (none,.alu (.mulWide 32 true) (r+2) [.reg (loadR L-1),.imm (3*L*bytes L)]),
   (none,.alu (.add 64) (r+3) [.reg (r+1),.reg (r+2)]),
   (none,if L = 4 then .alu (.shl 64) (r+4) [.reg (digitR L),.imm 10]
          else .alu (.mulLo 64) (r+4) [.reg (digitR L),.imm (bytes L)]),
   (none,.alu (.add 64) (r+5) [.reg (r+3),.reg (r+4)])]
def put (L i : Nat) : Code :=
  [(none,.st .weak (.sp .global) 8 (.disp (dest L) 64 ((span L : Int)+8*i)) [.reg (loadR L+i)])]
def stores (L : Nat) := unroll (put L) 0 (words L) ++ [(none,.exit),(none,.exit)]
def finish (L : Nat) := column L ++ (unroll (grab L) 0 (words L) ++ (target L ++ stores L))
def invTail (L : Nat) := ProductNTT.code (c L) ++ (advance L ++ finish L)
def wipeTail (L : Nat) := wipe L ++ (setup L ++ invTail L)
def program (L : Nat) := lead L ++ wipeTail L
def kernel (L : Nat) (pre : Code) : KDecoded :=
  let name := if L = 4 then "_ZN6explut2pe7executeINS0_2PEILi4ELi24EE5peMulEEEvT_i"
              else "_ZN6explut2pe7executeINS0_2PEILi7ELi126EE5peMulEEEvT_i"
  let localName := if L = 4 then "__local_depot3" else "__local_depot17"
  { body := pre ++ program L, sregs := [.ntid .x,.ctaid .x,.tid .x],
    V := ⟨[⟨name ++ "_param_0", .param, 262144, 40, 8, []⟩,
           ⟨name ++ "_param_1", .param, 524288, 4, 4, []⟩,
           ⟨localName, .local, depot, if L = 4 then 3072 else 7280, if L = 4 then 8 else 16, []⟩]⟩,
    ext := none, dirs := [], peers := false, paired := false, warned := {} }

end MulTail
end ExpLUT

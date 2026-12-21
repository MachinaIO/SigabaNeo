import ExpLUT.DigitNTT

/-! Full peDigits template. The instructions from 70 through 149 are
the compiler's four-at-a-time loop. They are present in the production
template even though the remainder at PC 69 is always below three. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace Digit
open Switch (unroll)

def magic (L : Nat) := if L = 4 then 715827883 else 818089009
def shift (L : Nat) := if L = 4 then 1 else 2
def exitAt (L : Nat) := if L = 4 then 1476 else 1875
def copyAt (L : Nat) := if L = 4 then 234 else 249
def wipeAt (L : Nat) := if L = 4 then 492 else 699
def towerAt (L : Nat) := if L = 4 then 499 else 706

def head (L : Nat) : Code := [
  (none,.alu .mov 3 [.imm depot]),
  (none,.ld .weak (.sp .param) 4 [4] (.imm 524288)),
  (none,.ld .weak (.sp .param) 8 [5] (.imm 262152)),
  (none,.ld .weak (.sp .param) 8 [6] (.imm 262144)),
  (none,.alu (.add 64) 7 [.reg 3,.imm 0]),
  (none,.alu (.add 64) 8 [.reg 3,.imm 0]),
  (none,.alu (.add 64) 9 [.reg 3,.imm (bytes L)]),
  (none,.alu .mov 10 [.reg 0]),
  (none,.alu .mov 11 [.reg 1]),
  (none,.alu .mov 12 [.reg 2]),
  (none,.alu (.madLo 32) 13 [.reg 11,.reg 10,.reg 12]),
  (none,.alu (.setp .ge 32 true) 14 [.reg 13,.reg 4]),
  (some (14,true),.bra (exitAt L))]

def divide (L d a k : Nat) : Code := [
  (none,.alu (.mulHi 32 true) d [.reg a,.imm (magic L)]),
  (none,.alu (.shr 32 false) (d+1) [.reg d,.imm 31]),
  (none,.alu (.shr 32 true) (d+2) [.reg d,.imm k]),
  (none,.alu (.add 32) (d+3) [.reg (d+2),.reg (d+1)])]

def index (L : Nat) : Code :=
  [(none,.alu .mov 15 [.reg 5]),(none,.alu .mov 16 [.reg 6])] ++
  divide L 17 13 (shift L+1) ++
  [(none,.alu (.mulLo 32) 21 [.reg 20,.imm (6*L)]),
   (none,.alu (.sub 32) 22 [.reg 13,.reg 21])] ++
  divide L 23 22 (shift L) ++
  [(none,.alu (.mulLo 32) 27 [.reg 26,.imm (6*L)]),
   (none,.alu (.add 32) 28 [.reg 20,.imm (3*L)]),
   (none,.alu (.mulLo 32) 29 [.reg 26,.imm (3*L)]),
   (none,.alu (.sub 32) 30 [.reg 22,.reg 29]),
   (none,.alu .mov 31 [.imm 0]),(none,.alu .mov 32 [.reg 8]),(none,.alu .mov 33 [.reg 31])]

def clear (L : Nat) : Code := [
  (none,.st .weak (.sp .local) 4 (.disp 32 64 0) [.reg 31,.reg 31]),
  (none,.alu (.add 64) 32 [.reg 32,.imm 8]),
  (none,.alu (.add 32) 33 [.reg 33,.imm 1]),
  (none,.alu (.setp .lt 32 false) 34 [.reg 33,.imm (words L)]),
  (some (34,true),.bra 32)]

def prep (L : Nat) : Code := [
  (none,.alu (.mulHi 32 true) 35 [.reg 30,.imm 1431655766]),
  (none,.alu (.shr 32 false) 36 [.reg 35,.imm 31]),
  (none,.alu (.add 32) 37 [.reg 35,.reg 36]),
  (none,.alu (.cvt 64 32 true) 38 [.reg 37]),
  (none,.alu (.add 32) 39 [.reg 28,.reg 27]),
  (none,.alu (.cvt 64 32 true) 40 [.reg 39]),
  (none,.alu (.mulWide 32 true) 41 [.reg 37,.imm 8]),
  (none,.alu (.add 64) 42 [.reg 16,.reg 41]),
  (none,.alu (.mulLo 32) 43 [.reg 37,.imm 3]),
  (none,.alu (.sub 32) 44 [.reg 30,.reg 43]),
  (none,.alu (.add 32) 45 [.reg 44,.imm 1]),
  (none,.ld .weak (.sp .global) 8 [46] (.disp 42 64 0)),
  (none,.alu (.and 32) 47 [.reg 45,.imm 3]),
  (none,.alu (.sub 32) 48 [.reg 45,.reg 47]),
  (none,.alu .mov 49 [.imm 0]),
  (none,if L = 4 then .alu (.shl 64) 50 [.reg 40,.imm 10]
        else .alu (.mulLo 64) 50 [.reg 40,.imm (bytes L)]),
  (none,.alu (.add 64) 51 [.reg 15,.reg 50]),
  (none,.alu (.shl 64) 52 [.reg 38,.imm 7]),
  (none,.alu (.add 64) 53 [.reg 51,.reg 52])]

def dead : Code := [
  (none,.alu .mov 66 [.reg 48]),
  (none,.alu (.and 64) 67 [.reg 62, .imm 1023]),
  (none,.alu (.sub 64) 68 [.reg 62, .reg 67]),
  (none,.alu (.shr 64 true) 69 [.reg 68, .imm 63]),
  (none,.alu (.shr 64 false) 70 [.reg 69, .imm 54]),
  (none,.alu (.add 64) 71 [.reg 68, .reg 70]),
  (none,.alu (.shr 64 false) 72 [.reg 71, .imm 10]),
  (none,.alu (.setp .gt 64 false) 73 [.reg 67, .imm 512]),
  (none,.alu (.setp .eq 64 true) 74 [.reg 67, .imm 512]),
  (none,.alu (.and 64) 75 [.reg 72, .imm 1]),
  (none,.alu (.setp .eq 64 false) 76 [.reg 75, .imm 1]),
  (none,.alu (.and 1) 77 [.reg 74, .reg 76]),
  (none,.alu (.or 1) 78 [.reg 73, .reg 77]),
  (none,.alu (.or 64) 79 [.reg 67, .imm 18446744073709550592]),
  (none,.alu .selp 80 [.reg 79, .reg 67, .reg 78]),
  (none,.alu (.sub 64) 81 [.reg 62, .reg 80]),
  (none,.alu (.shr 64 true) 82 [.reg 81, .imm 63]),
  (none,.alu (.shr 64 false) 83 [.reg 82, .imm 54]),
  (none,.alu (.add 64) 84 [.reg 81, .reg 83]),
  (none,.alu (.shr 64 true) 85 [.reg 84, .imm 10]),
  (none,.alu (.and 64) 86 [.reg 85, .imm 1023]),
  (none,.alu (.sub 64) 87 [.reg 85, .reg 86]),
  (none,.alu (.shr 64 true) 88 [.reg 87, .imm 63]),
  (none,.alu (.shr 64 false) 89 [.reg 88, .imm 54]),
  (none,.alu (.add 64) 90 [.reg 87, .reg 89]),
  (none,.alu (.shr 64 false) 91 [.reg 90, .imm 10]),
  (none,.alu (.setp .gt 64 false) 92 [.reg 86, .imm 512]),
  (none,.alu (.setp .eq 64 true) 93 [.reg 86, .imm 512]),
  (none,.alu (.and 64) 94 [.reg 91, .imm 1]),
  (none,.alu (.setp .eq 64 false) 95 [.reg 94, .imm 1]),
  (none,.alu (.and 1) 96 [.reg 93, .reg 95]),
  (none,.alu (.or 1) 97 [.reg 92, .reg 96]),
  (none,.alu (.or 64) 98 [.reg 86, .imm 18446744073709550592]),
  (none,.alu .selp 99 [.reg 98, .reg 86, .reg 97]),
  (none,.alu (.sub 64) 100 [.reg 85, .reg 99]),
  (none,.alu (.shr 64 true) 101 [.reg 100, .imm 63]),
  (none,.alu (.shr 64 false) 102 [.reg 101, .imm 54]),
  (none,.alu (.add 64) 103 [.reg 100, .reg 102]),
  (none,.alu (.shr 64 true) 104 [.reg 103, .imm 10]),
  (none,.alu (.and 64) 105 [.reg 104, .imm 1023]),
  (none,.alu (.sub 64) 106 [.reg 104, .reg 105]),
  (none,.alu (.shr 64 true) 107 [.reg 106, .imm 63]),
  (none,.alu (.shr 64 false) 108 [.reg 107, .imm 54]),
  (none,.alu (.add 64) 109 [.reg 106, .reg 108]),
  (none,.alu (.shr 64 false) 110 [.reg 109, .imm 10]),
  (none,.alu (.setp .gt 64 false) 111 [.reg 105, .imm 512]),
  (none,.alu (.setp .eq 64 true) 112 [.reg 105, .imm 512]),
  (none,.alu (.and 64) 113 [.reg 110, .imm 1]),
  (none,.alu (.setp .eq 64 false) 114 [.reg 113, .imm 1]),
  (none,.alu (.and 1) 115 [.reg 112, .reg 114]),
  (none,.alu (.or 1) 116 [.reg 111, .reg 115]),
  (none,.alu (.or 64) 117 [.reg 105, .imm 18446744073709550592]),
  (none,.alu .selp 118 [.reg 117, .reg 105, .reg 116]),
  (none,.alu (.sub 64) 119 [.reg 104, .reg 118]),
  (none,.alu (.shr 64 true) 120 [.reg 119, .imm 63]),
  (none,.alu (.shr 64 false) 121 [.reg 120, .imm 54]),
  (none,.alu (.add 64) 122 [.reg 119, .reg 121]),
  (none,.alu (.shr 64 true) 123 [.reg 122, .imm 10]),
  (none,.alu (.and 64) 124 [.reg 123, .imm 1023]),
  (none,.alu (.sub 64) 125 [.reg 123, .reg 124]),
  (none,.alu (.shr 64 true) 126 [.reg 125, .imm 63]),
  (none,.alu (.shr 64 false) 127 [.reg 126, .imm 54]),
  (none,.alu (.add 64) 128 [.reg 125, .reg 127]),
  (none,.alu (.shr 64 false) 129 [.reg 128, .imm 10]),
  (none,.alu (.setp .gt 64 false) 130 [.reg 124, .imm 512]),
  (none,.alu (.setp .eq 64 true) 131 [.reg 124, .imm 512]),
  (none,.alu (.and 64) 132 [.reg 129, .imm 1]),
  (none,.alu (.setp .eq 64 false) 133 [.reg 132, .imm 1]),
  (none,.alu (.and 1) 134 [.reg 131, .reg 133]),
  (none,.alu (.or 1) 135 [.reg 130, .reg 134]),
  (none,.alu (.or 64) 136 [.reg 124, .imm 18446744073709550592]),
  (none,.alu .selp 64 [.reg 136, .reg 124, .reg 135]),
  (none,.alu (.sub 64) 137 [.reg 123, .reg 64]),
  (none,.alu (.shr 64 true) 138 [.reg 137, .imm 63]),
  (none,.alu (.shr 64 false) 139 [.reg 138, .imm 54]),
  (none,.alu (.add 64) 140 [.reg 137, .reg 139]),
  (none,.alu (.shr 64 true) 62 [.reg 140, .imm 10]),
  (none,.alu (.add 32) 66 [.reg 66, .imm 4294967292]),
  (none,.alu (.setp .ne 32 true) 141 [.reg 66, .imm 0])]

def emit4 : Code := [
  (none,.alu (.setp .gt 64 true) 194 [.reg 64, .imm 18446744073709551615]),
  (some (194,true),.bra 211),
  (none,.ld .weak (.sp .global) 8 [59] (.disp 16 64 0)),
  (none,.alu (.shl 64) 195 [.reg 54, .imm 3]),
  (none,.alu (.add 64) 196 [.reg 8, .reg 195]),
  (none,.alu (.add 64) 197 [.reg 59, .reg 64]),
  (none,.alu .mov 198 [.imm 0]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 0) [.reg 197]),
  (none,.alu .mov 199 [.reg 198]),
  (some (194,true),.bra 219),
  (none,.ld .weak (.sp .global) 8 [199] (.disp 16 64 8)),
  (none,.alu (.add 64) 200 [.reg 199, .reg 64]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 128) [.reg 200]),
  (some (194,true),.bra 223),
  (none,.ld .weak (.sp .global) 8 [198] (.disp 16 64 16)),
  (none,.alu (.add 64) 201 [.reg 198, .reg 64]),
  (none,.alu .mov 202 [.imm 0]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 256) [.reg 201]),
  (some (194,true),.bra 228),
  (none,.ld .weak (.sp .global) 8 [202] (.disp 16 64 24)),
  (none,.alu (.add 64) 203 [.reg 202, .reg 64]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 384) [.reg 203])]

def emit7 : Code := [
  (none,.alu (.setp .gt 64 true) 194 [.reg 64, .imm 18446744073709551615]),
  (some (194,true),.bra 211),
  (none,.ld .weak (.sp .global) 8 [59] (.disp 16 64 0)),
  (none,.alu (.shl 64) 195 [.reg 54, .imm 3]),
  (none,.alu (.add 64) 196 [.reg 8, .reg 195]),
  (none,.alu (.add 64) 197 [.reg 59, .reg 64]),
  (none,.alu .mov 198 [.imm 0]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 0) [.reg 197]),
  (none,.alu .mov 199 [.reg 198]),
  (some (194,true),.bra 219),
  (none,.ld .weak (.sp .global) 8 [199] (.disp 16 64 8)),
  (none,.alu (.add 64) 200 [.reg 199, .reg 64]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 128) [.reg 200]),
  (some (194,true),.bra 223),
  (none,.ld .weak (.sp .global) 8 [198] (.disp 16 64 16)),
  (none,.alu (.add 64) 201 [.reg 198, .reg 64]),
  (none,.alu .mov 202 [.imm 0]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 256) [.reg 201]),
  (none,.alu .mov 203 [.reg 202]),
  (some (194,true),.bra 229),
  (none,.ld .weak (.sp .global) 8 [203] (.disp 16 64 24)),
  (none,.alu (.add 64) 204 [.reg 203, .reg 64]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 384) [.reg 204]),
  (some (194,true),.bra 233),
  (none,.ld .weak (.sp .global) 8 [202] (.disp 16 64 32)),
  (none,.alu (.add 64) 205 [.reg 202, .reg 64]),
  (none,.alu .mov 206 [.imm 0]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 512) [.reg 205]),
  (none,.alu .mov 207 [.reg 206]),
  (some (194,true),.bra 239),
  (none,.ld .weak (.sp .global) 8 [207] (.disp 16 64 40)),
  (none,.alu (.add 64) 208 [.reg 207, .reg 64]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 640) [.reg 208]),
  (some (194,true),.bra 243),
  (none,.ld .weak (.sp .global) 8 [206] (.disp 16 64 48)),
  (none,.alu (.add 64) 209 [.reg 206, .reg 64]),
  (none,.st .weak (.sp .local) 8 (.disp 196 64 768) [.reg 209])]

def startX : Code := [
  (none,.alu (.cvt 64 32 true) 54 [.reg 49]),
  (none,.alu (.mulWide 32 true) 55 [.reg 49, .imm 8]),
  (none,.alu (.add 64) 56 [.reg 53, .reg 55]),
  (none,.alu (.shr 64 false) 57 [.reg 46, .imm 1]),
  (none,.ld .weak (.sp .global) 8 [58] (.disp 56 64 0)),
  (none,.alu .mov 59 [.imm 0]),
  (none,.alu (.setp .gt 64 true) 60 [.reg 58, .reg 57]),
  (none,.alu .selp 61 [.reg 46, .imm 0, .reg 60]),
  (none,.alu (.sub 64) 62 [.reg 58, .reg 61]),
  (none,.alu (.setp .lt 32 true) 63 [.reg 44, .imm 0]),
  (none,.alu .mov 64 [.reg 59]),
  (some (63,true),.bra 208),
  (none,.alu (.setp .lt 32 false) 65 [.reg 44, .imm 3]),
  (some (65,true),.bra 150)]


def balancedCode (d x : Nat) : Code := [
  (none,.alu (.and 64) d [.reg x,.imm 1023]),
  (none,.alu (.sub 64) (d+1) [.reg x,.reg d]),
  (none,.alu (.shr 64 true) (d+2) [.reg (d+1),.imm 63]),
  (none,.alu (.shr 64 false) (d+3) [.reg (d+2),.imm 54]),
  (none,.alu (.add 64) (d+4) [.reg (d+1),.reg (d+3)]),
  (none,.alu (.shr 64 false) (d+5) [.reg (d+4),.imm 10]),
  (none,.alu (.setp .gt 64 false) (d+6) [.reg d,.imm 512]),
  (none,.alu (.setp .eq 64 true) (d+7) [.reg d,.imm 512]),
  (none,.alu (.and 64) (d+8) [.reg (d+5),.imm 1]),
  (none,.alu (.setp .eq 64 false) (d+9) [.reg (d+8),.imm 1]),
  (none,.alu (.and 1) (d+10) [.reg (d+7),.reg (d+9)]),
  (none,.alu (.or 1) (d+11) [.reg (d+6),.reg (d+10)]),
  (none,.alu (.or 64) (d+12) [.reg d,.imm 18446744073709550592]),
  (none,.alu .selp 64 [.reg (d+12),.reg d,.reg (d+11)])]

def nextCode (d : Nat) : Code := [
  (none,.alu (.shr 64 true) (d+1) [.reg d,.imm 63]),
  (none,.alu (.shr 64 false) (d+2) [.reg (d+1),.imm 54]),
  (none,.alu (.add 64) (d+3) [.reg d,.reg (d+2)]),
  (none,.alu (.shr 64 true) (d+4) [.reg (d+3),.imm 10])]

def rounding : Code :=
  [(none,.alu (.setp .eq 32 true) 142 [.reg 47,.imm 0]),(some (142,true),.bra 208),
   (none,.alu (.setp .eq 32 true) 143 [.reg 47,.imm 1])] ++
  balancedCode 144 62 ++
  [(none,.alu (.sub 64) 157 [.reg 62,.reg 64]),(some (143,true),.bra 208)] ++
  nextCode 157 ++ [(none,.alu (.setp .eq 32 true) 162 [.reg 47,.imm 2])] ++
  balancedCode 163 161 ++
  [(none,.alu (.sub 64) 176 [.reg 161,.reg 64]),(some (162,true),.bra 208)] ++
  nextCode 176 ++ balancedCode 181 180

def emit (L : Nat) := if L = 4 then emit4 else emit7

def back (L : Nat) : Code :=
  let a := copyReg L
  [(none,.alu (.cvt 32 64 false) (a-2) [.reg 54]),
   (none,.alu (.add 32) 49 [.reg (a-2),.imm 1]),
   (none,.alu (.setp .lt 32 false) (a-1) [.reg 49,.imm 16]),
   (some (a-1,true),.bra 56)]

def coeff (L : Nat) (mark : Guard Reg × Instr Reg) :=
  startX ++ (dead ++ (mark :: (rounding ++ (emit L ++ back L))))

def load (a b i : Nat) : Code := [(none,.ld .weak (.sp .local) 8 [a+i] (.disp b 64 (8*i)))]
def save (L i : Nat) : Code := [(none,.st .weak (.sp .local) 8 (.disp 9 64 (8*i))
  [.reg (if i = 0 then copyReg L else copyReg L+1+i)])]

def copy (L : Nat) : Code :=
  load (copyReg L) 8 0 ++ [(none,.alu .mov (copyReg L+1) [.imm 0])] ++
  unroll (load (copyReg L+1) 8) 1 (words L-1) ++ unroll (save L) 0 (words L) ++
  [(none,.alu .mov (first L-4) [.reg 7])]

def wipe (L : Nat) : Code :=
  let a := first L
  [(none,.alu .mov (a-3) [.imm 0]),
   (none,.st .weak (.sp .local) 4 (.disp (a-4) 64 0) [.reg (a-3),.reg (a-3)]),
   (none,.alu (.add 64) (a-4) [.reg (a-4),.imm 8]),
   (none,.alu (.add 64) (copyReg L+1) [.reg (copyReg L+1),.imm 1]),
   (none,.alu (.setp .lt 64 false) (a-2) [.reg (copyReg L+1),.imm (words L)]),
   (some (a-2,true),.bra (wipeAt L)),
   (none,.alu .mov (a-1) [.reg 16])]

def advance (L : Nat) : Code :=
  let a := first L
  [(none,.alu (.add 64) (a-1) [.reg (a-1),.imm 8]),
   (none,.alu (.add 64) 9 [.reg 9,.imm 128]),
   (none,.alu (.add 64) 7 [.reg 7,.imm 128]),
   (none,.alu (.add 64) 16 [.reg 16,.imm 512]),
   (none,.alu (.add 32) (a-3) [.reg (a-3),.imm 1]),
   (none,.alu (.setp .lt 32 false) (a+673) [.reg (a-3),.imm L]),
   (some (a+673,true),.bra (towerAt L))]

def loop (L : Nat) := body L (first L) (nodes L) ++ advance L

def indexAgain (L d : Nat) : Code :=
  [(none,.alu .mov d [.reg 2]),(none,.alu .mov (d+1) [.reg 0]),(none,.alu .mov (d+2) [.reg 1]),
   (none,.alu (.madLo 32) (d+3) [.reg (d+2),.reg (d+1),.reg d])] ++
  divide L (d+4) (d+3) (shift L+1)

def outputReg (L : Nat) := first L+695
def outputBase (L : Nat) := outputReg L+words L+3
def store (L i : Nat) : Code := [(none,.st .weak (.sp .global) 8
  (.disp (outputBase L) 64 (8*i)) [.reg (outputReg L+i)])]

def finish (L : Nat) : Code :=
  let d := first L+674
  let z := outputReg L+words L
  indexAgain L d ++
  [(none,.alu (.mulLo 32) (d+8) [.reg (d+7),.imm (6*L)]),
   (none,.alu (.sub 32) (d+9) [.reg (d+3),.reg (d+8)]),
   (none,.ld .weak (.sp .param) 8 [d+10] (.imm 262160)),
   (none,.alu .mov (d+11) [.reg (d+10)])] ++
  indexAgain L (d+12) ++ [(none,.alu (.add 64) (d+20) [.reg 3,.imm 0])] ++
  unroll (load (outputReg L) (d+20)) 0 (words L) ++
  [(none,.alu (.mulWide 32 true) z [.reg (d+19),.imm (6*L*bytes L)]),
   (none,.alu (.add 64) (z+1) [.reg (d+11),.reg z]),
   (none,.alu (.mulWide 32 true) (z+2) [.reg (d+9),.imm (bytes L)]),
   (none,.alu (.add 64) (z+3) [.reg (z+1),.reg (z+2)])] ++
  unroll (store L) 0 (words L) ++ [(none,.exit),(none,.exit)]

def prod : Guard Reg × Instr Reg := (some (141,true),.bra 71)

def program (L : Nat) (mark : Guard Reg × Instr Reg) :=
  head L ++ index L ++ clear L ++ prep L ++ coeff L mark ++ copy L ++ wipe L ++ loop L ++ finish L

def kernel (L : Nat) : KDecoded :=
  let name := if L = 4 then "_ZN6explut2pe7executeINS0_2PEILi4ELi24EE8peDigitsEEEvT_i"
              else "_ZN6explut2pe7executeINS0_2PEILi7ELi126EE8peDigitsEEEvT_i"
  let localName := if L = 4 then "__local_depot2" else "__local_depot16"
  { body := program L prod, sregs := [.ntid .x,.ctaid .x,.tid .x],
    V := ⟨[⟨name ++ "_param_0", .param, 262144, 24, 8, []⟩,
           ⟨name ++ "_param_1", .param, 524288, 4, 4, []⟩,
           ⟨localName, .local, depot, 2*bytes L, 8, []⟩]⟩,
    ext := none, dirs := [], peers := false, paired := false, warned := {} }

def rank (L pc : Nat) :=
  if pc = 32 ∨ pc = towerAt L then 0
  else if pc = wipeAt L then 1
  else if pc = wipeAt L+1 then 0
  else Checked.credit 56 60 pc

end Digit
open Digit

theorem digit_rank {L : Nat} (shape : L = 4 ∨ L = 7) :
    Checked.ranked (Digit.rank L) (program L Checked.impossible) = true ∧
    Checked.Mask (program L Digit.prod) (program L Checked.impossible) := by
  have changed : program L Checked.impossible = (program L Digit.prod).set 149 Checked.impossible := by
    rcases shape with rfl|rfl <;> rfl
  refine ⟨by rcases shape with rfl|rfl <;> decide +kernel,?_⟩
  rw [changed]
  refine ⟨List.length_set,?_⟩
  intro pc
  by_cases eq : pc = 149
  · subst pc; right
    rw [← changed]
    rcases shape with rfl|rfl <;> rfl
  · left; simp [Ne.symm eq]

#print axioms digit_rank
end ExpLUT

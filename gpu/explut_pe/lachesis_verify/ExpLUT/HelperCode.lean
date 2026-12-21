import ExpLUT.HelperRound
import ExpLUT.MacRun

/-! Body template for the production peHelper specializations. Coefficients
14 and 15 are interleaved, and the second half of the sum reload is reversed. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)

def lead4 : Code := [
  (none,.alu .mov 3 [.imm 786432]),
  (none,.alu (.sub 64) 4 [.reg 3, .imm 0]),
  (none,.alu (.setp .lt 64 false) 5 [.reg 4, .imm 16777216]),
  (none,.alu .selp 6 [.reg 4, .imm 2147483648, .reg 5]),
  (none,.alu (.add 64) 7 [.reg 6, .imm 17592186044416]),
  (none,.ld .weak (.sp .param) 1 [8, 9, 10, 11] (.imm 262176))]

def guard4 : Code := [
  (none,.ld .weak (.sp .param) 4 [12] (.imm 524288)),
  (none,.ld .weak (.sp .param) 8 [13] (.imm 262160)),
  (none,.ld .weak (.sp .param) 8 [14] (.imm 262152)),
  (none,.ld .weak (.sp .param) 8 [15] (.imm 262144)),
  (none,.alu .mov 16 [.reg 15]),
  (none,.alu .mov 17 [.reg 0]),
  (none,.alu .mov 18 [.reg 1]),
  (none,.alu .mov 19 [.reg 2]),
  (none,.alu (.madLo 32) 20 [.reg 18, .reg 17, .reg 19]),
  (none,.alu (.setp .ge 32 true) 21 [.reg 20, .reg 12]),
  (some (21,true),.bra 4753)]

def init4 : Code := [
  (none,.alu (.mulHi 32 true) 22 [.reg 20, .imm 715827883]),
  (none,.alu (.shr 32 false) 23 [.reg 22, .imm 31]),
  (none,.alu (.shr 32 true) 24 [.reg 22, .imm 2]),
  (none,.alu (.add 32) 25 [.reg 24, .reg 23]),
  (none,.alu (.mulLo 32) 26 [.reg 25, .imm 24]),
  (none,.alu (.sub 32) 27 [.reg 20, .reg 26]),
  (none,.alu .mov 28 [.reg 13]),
  (none,.alu .mov 29 [.reg 14]),
  (none,.alu (.add 64) 30 [.reg 3, .imm 1024]),
  (none,.alu .mov 31 [.imm 0]),
  (none,.alu .mov 32 [.reg 31])]

def clear4 : Code := [
  (none,.st .weak (.sp .local) 4 (.disp 30 64 0) [.reg 31, .reg 31]),
  (none,.alu (.add 64) 30 [.reg 30, .imm 8]),
  (none,.alu (.add 32) 32 [.reg 32, .imm 1]),
  (none,.alu (.setp .lt 32 false) 33 [.reg 32, .imm 128]),
  (some (33,true),.bra 28)]

def beginLoop4 : Code := [
  (none,.alu (.sub 32) 34 [.reg 20, .reg 27]),
  (none,.alu (.cvt 64 32 true) 35 [.reg 27]),
  (none,.alu .mov 36 [.imm 0]),
  (none,.alu .mov 37 [.imm 0])]

def index4 : Code := [
  (none,.alu (.and 16) 38 [.reg 37, .imm 255]),
  (none,.alu (.mulWide 16 false) 39 [.reg 38, .imm 43691]),
  (none,.alu (.shr 32 false) 40 [.reg 39, .imm 19]),
  (none,.alu (.cvt 16 32 false) 41 [.reg 40]),
  (none,.alu (.mulLo 16) 42 [.reg 41, .imm 12]),
  (none,.alu (.sub 16) 43 [.reg 38, .reg 42]),
  (none,.alu (.mulWide 16 false) 44 [.reg 43, .imm 43691]),
  (none,.alu (.shr 32 false) 45 [.reg 44, .imm 17]),
  (none,.alu (.cvt 16 32 false) 46 [.reg 45]),
  (none,.alu (.add 16) 47 [.reg 43, .reg 46]),
  (none,.alu (.cvt 16 32 false) 48 [.reg 36]),
  (none,.alu (.and 16) 49 [.reg 48, .imm 255]),
  (none,.alu (.mulWide 16 false) 50 [.reg 49, .imm 43691]),
  (none,.alu (.shr 32 false) 51 [.reg 50, .imm 19]),
  (none,.alu (.cvt 16 32 false) 52 [.reg 51]),
  (none,.alu (.mulWide 32 false) 53 [.reg 51, .imm 24]),
  (none,.alu (.mulLo 16) 54 [.reg 52, .imm 12]),
  (none,.alu (.sub 16) 55 [.reg 48, .reg 54]),
  (none,.alu (.and 16) 56 [.reg 55, .imm 255]),
  (none,.alu (.mulWide 16 false) 57 [.reg 56, .imm 43691]),
  (none,.alu (.add 64) 58 [.reg 53, .reg 35]),
  (none,.alu (.shr 32 false) 59 [.reg 57, .imm 17]),
  (none,.alu (.mulWide 32 false) 60 [.reg 59, .imm 8]),
  (none,.alu (.add 64) 61 [.reg 16, .reg 60]),
  (none,.alu (.shl 64) 62 [.reg 58, .imm 10]),
  (none,.alu (.add 64) 63 [.reg 28, .reg 62]),
  (none,.alu (.mulWide 32 false) 64 [.reg 59, .imm 128]),
  (none,.alu (.add 64) 65 [.reg 63, .reg 64]),
  (none,.ld .weak (.sp .global) 8 [66] (.disp 61 64 0)),
  (none,.alu (.shr 64 false) 67 [.reg 66, .imm 1]),
  (none,.alu (.add 16) 68 [.reg 47, .imm 1]),
  (none,.alu (.and 16) 69 [.reg 68, .imm 3]),
  (none,.alu (.setp .eq 16 true) 70 [.reg 69, .imm 0])]

def before4 : Code := [
  (none,.alu (.add 32) 1081 [.reg 34, .reg 36])]

def wipe4 : Code := [
  (none,.alu (.add 64) 1082 [.reg 7, .imm 1024]),
  (none,.alu (.add 64) 1083 [.reg 3, .imm 0]),
  (none,.alu (.shl 64) 1084 [.reg 1076, .imm 3]),
  (none,.alu (.add 64) 1085 [.reg 1083, .reg 1084]),
  (none,.alu .mov 1086 [.imm 0]),
  (none,.st .weak (.sp .local) 4 (.disp 1085 64 0) [.reg 1086, .reg 1086]),
  (none,.alu (.add 64) 1076 [.reg 1076, .imm 1]),
  (none,.alu (.setp .lt 64 false) 1087 [.reg 1076, .imm 128]),
  (some (1087,true),.bra 1449),
  (none,.alu (.cvt 64 32 true) 1088 [.reg 1081])]

def base4 : Code := [
  (none,.alu (.add 64) 1089 [.reg 7, .imm 1024]),
  (none,.alu (.sub 64) 1090 [.reg 1082, .imm 17592186044416]),
  (none,.alu (.setp .lt 64 false) 1091 [.reg 1090, .imm 16777216]),
  (none,.alu .selp 1092 [.reg 1090, .imm 2147483648, .reg 1091]),
  (none,.alu (.add 64) 1093 [.reg 1092, .imm 0]),
  (none,.alu (.add 64) 1094 [.reg 3, .imm 2048]),
  (none,.alu (.add 64) 1095 [.reg 3, .imm 0]),
  (none,.alu (.shl 64) 1096 [.reg 1088, .imm 10]),
  (none,.alu (.add 64) 1097 [.reg 29, .reg 1096]),
  (none,.alu (.mulWide 32 true) 1098 [.reg 1086, .imm 128]),
  (none,.alu (.add 64) 1099 [.reg 1097, .reg 1098]),
  (none,.alu (.add 64) 1100 [.reg 1095, .reg 1098]),
  (none,.alu (.add 64) 1101 [.reg 1094, .reg 1098])]

def advance4 : Code := [
  (none,.alu (.add 32) 1086 [.reg 1086, .imm 1]),
  (none,.alu (.setp .lt 32 false) 3576 [.reg 1086, .imm 4]),
  (some (3576,true),.bra 1459)]

def repeatK4 : Code := [
  (none,.alu (.add 32) 36 [.reg 36, .imm 1]),
  (none,.alu (.setp .lt 32 false) 3707 [.reg 36, .imm 24]),
  (none,.alu (.add 16) 37 [.reg 37, .imm 1]),
  (some (3707,true),.bra 37)]

def addressDst4 : Code := [
  (none,.ld .weak (.sp .param) 8 [3708] (.imm 262168)),
  (none,.alu .mov 3709 [.reg 3708]),
  (none,.alu .mov 3710 [.reg 2]),
  (none,.alu .mov 3711 [.reg 0]),
  (none,.alu .mov 3712 [.reg 1]),
  (none,.alu (.madLo 32) 3713 [.reg 3712, .reg 3711, .reg 3710]),
  (none,.alu (.setp .eq 16 true) 3714 [.reg 8, .imm 0]),
  (none,.alu (.mulWide 32 true) 3715 [.reg 3713, .imm 1024]),
  (none,.alu (.add 64) 3716 [.reg 3709, .reg 3715]),
  (some (3714,true),.bra 4625)]

def lead7 : Code := [
  (none,.alu .mov 3 [.imm 786432]),
  (none,.ld .weak (.sp .param) 1 [4, 5, 6, 7] (.imm 262176))]

def guard7 : Code := [
  (none,.ld .weak (.sp .param) 4 [8] (.imm 524288)),
  (none,.ld .weak (.sp .param) 8 [9] (.imm 262160)),
  (none,.ld .weak (.sp .param) 8 [10] (.imm 262152)),
  (none,.ld .weak (.sp .param) 8 [11] (.imm 262144)),
  (none,.alu (.add 64) 12 [.reg 3, .imm 0]),
  (none,.alu (.add 64) 13 [.reg 3, .imm 1792]),
  (none,.alu (.add 64) 14 [.reg 3, .imm 3584]),
  (none,.alu .mov 15 [.reg 11]),
  (none,.alu .mov 16 [.reg 0]),
  (none,.alu .mov 17 [.reg 1]),
  (none,.alu .mov 18 [.reg 2]),
  (none,.alu (.madLo 32) 19 [.reg 17, .reg 16, .reg 18]),
  (none,.alu (.setp .ge 32 true) 20 [.reg 19, .reg 8]),
  (some (20,true),.bra 5616)]

def init7 : Code := [
  (none,.alu (.mulHi 32 true) 21 [.reg 19, .imm 818089009]),
  (none,.alu (.shr 32 false) 22 [.reg 21, .imm 31]),
  (none,.alu (.shr 32 true) 23 [.reg 21, .imm 3]),
  (none,.alu (.add 32) 24 [.reg 23, .reg 22]),
  (none,.alu (.mulLo 32) 25 [.reg 24, .imm 42]),
  (none,.alu (.sub 32) 26 [.reg 19, .reg 25]),
  (none,.alu .mov 27 [.reg 9]),
  (none,.alu .mov 28 [.reg 10]),
  (none,.alu .mov 29 [.imm 0]),
  (none,.alu .mov 30 [.reg 13]),
  (none,.alu .mov 31 [.reg 29])]

def clear7 : Code := [
  (none,.st .weak (.sp .local) 4 (.disp 30 64 0) [.reg 29, .reg 29]),
  (none,.alu (.add 64) 30 [.reg 30, .imm 8]),
  (none,.alu (.add 32) 31 [.reg 31, .imm 1]),
  (none,.alu (.setp .lt 32 false) 32 [.reg 31, .imm 224]),
  (some (32,true),.bra 27)]

def beginLoop7 : Code := [
  (none,.alu (.sub 32) 33 [.reg 19, .reg 26]),
  (none,.alu (.cvt 64 32 true) 34 [.reg 26]),
  (none,.alu .mov 35 [.imm 0]),
  (none,.alu .mov 36 [.imm 0])]

def index7 : Code := [
  (none,.alu (.and 16) 37 [.reg 36, .imm 255]),
  (none,.alu (.mulWide 16 false) 38 [.reg 37, .imm 34329]),
  (none,.alu (.shr 32 false) 39 [.reg 38, .imm 16]),
  (none,.alu (.cvt 16 32 false) 40 [.reg 39]),
  (none,.alu (.sub 16) 41 [.reg 37, .reg 40]),
  (none,.alu (.shr 16 false) 42 [.reg 41, .imm 1]),
  (none,.alu (.add 16) 43 [.reg 42, .reg 40]),
  (none,.alu (.shr 16 false) 44 [.reg 43, .imm 4]),
  (none,.alu (.mulLo 16) 45 [.reg 44, .imm 21]),
  (none,.alu (.sub 16) 46 [.reg 37, .reg 45]),
  (none,.alu (.mulWide 16 false) 47 [.reg 46, .imm 43691]),
  (none,.alu (.shr 32 false) 48 [.reg 47, .imm 17]),
  (none,.alu (.cvt 16 32 false) 49 [.reg 48]),
  (none,.alu (.add 16) 50 [.reg 46, .reg 49]),
  (none,.alu (.cvt 16 32 false) 51 [.reg 35]),
  (none,.alu (.and 16) 52 [.reg 51, .imm 255]),
  (none,.alu (.mulWide 16 false) 53 [.reg 52, .imm 34329]),
  (none,.alu (.shr 32 false) 54 [.reg 53, .imm 16]),
  (none,.alu (.cvt 16 32 false) 55 [.reg 54]),
  (none,.alu (.sub 16) 56 [.reg 52, .reg 55]),
  (none,.alu (.shr 16 false) 57 [.reg 56, .imm 1]),
  (none,.alu (.add 16) 58 [.reg 57, .reg 55]),
  (none,.alu (.shr 16 false) 59 [.reg 58, .imm 4]),
  (none,.alu (.cvt 32 16 false) 60 [.reg 59]),
  (none,.alu (.mulWide 32 false) 61 [.reg 60, .imm 42]),
  (none,.alu (.mulLo 16) 62 [.reg 59, .imm 21]),
  (none,.alu (.sub 16) 63 [.reg 51, .reg 62]),
  (none,.alu (.and 16) 64 [.reg 63, .imm 255]),
  (none,.alu (.mulWide 16 false) 65 [.reg 64, .imm 43691]),
  (none,.alu (.add 64) 66 [.reg 61, .reg 34]),
  (none,.alu (.shr 32 false) 67 [.reg 65, .imm 17]),
  (none,.alu (.mulWide 32 false) 68 [.reg 67, .imm 8]),
  (none,.alu (.add 64) 69 [.reg 15, .reg 68]),
  (none,.alu (.mulLo 64) 70 [.reg 66, .imm 1792]),
  (none,.alu (.add 64) 71 [.reg 27, .reg 70]),
  (none,.alu (.mulWide 32 false) 72 [.reg 67, .imm 128]),
  (none,.alu (.add 64) 73 [.reg 71, .reg 72]),
  (none,.ld .weak (.sp .global) 8 [74] (.disp 69 64 0)),
  (none,.alu (.shr 64 false) 75 [.reg 74, .imm 1]),
  (none,.alu (.add 16) 76 [.reg 50, .imm 1]),
  (none,.alu (.and 16) 77 [.reg 76, .imm 3]),
  (none,.alu (.setp .eq 16 true) 78 [.reg 77, .imm 0])]

def before7 : Code := [
  (none,.alu (.add 32) 1184 [.reg 33, .reg 35]),
  (none,.alu (.cvt 64 32 true) 1185 [.reg 1184])]

def wipe7 : Code := [
  (none,.alu (.shl 64) 1186 [.reg 1175, .imm 3]),
  (none,.alu (.add 64) 1187 [.reg 12, .reg 1186]),
  (none,.alu .mov 1188 [.imm 0]),
  (none,.st .weak (.sp .local) 4 (.disp 1187 64 0) [.reg 1188, .reg 1188]),
  (none,.alu (.add 64) 1175 [.reg 1175, .imm 1]),
  (none,.alu (.setp .lt 64 false) 1189 [.reg 1175, .imm 224]),
  (some (1189,true),.bra 1745)]

def base7 : Code := [
  (none,.alu (.mulLo 64) 1190 [.reg 1185, .imm 1792]),
  (none,.alu (.add 64) 1191 [.reg 28, .reg 1190]),
  (none,.alu (.mulWide 32 true) 1192 [.reg 1188, .imm 128]),
  (none,.alu (.add 64) 1193 [.reg 1191, .reg 1192]),
  (none,.alu (.add 64) 1194 [.reg 12, .reg 1192]),
  (none,.alu (.add 64) 1195 [.reg 14, .reg 1192])]

def advance7 : Code := [
  (none,.alu (.add 32) 1188 [.reg 1188, .imm 1]),
  (none,.alu (.setp .lt 32 false) 3670 [.reg 1188, .imm 7]),
  (some (3670,true),.bra 1752)]

def repeatK7 : Code := [
  (none,.alu (.add 32) 35 [.reg 35, .imm 1]),
  (none,.alu (.setp .lt 32 false) 3895 [.reg 35, .imm 42]),
  (none,.alu (.add 16) 36 [.reg 36, .imm 1]),
  (some (3895,true),.bra 36)]

def addressDst7 : Code := [
  (none,.ld .weak (.sp .param) 8 [3896] (.imm 262168)),
  (none,.alu .mov 3897 [.reg 3896]),
  (none,.alu .mov 3898 [.reg 2]),
  (none,.alu .mov 3899 [.reg 0]),
  (none,.alu .mov 3900 [.reg 1]),
  (none,.alu (.madLo 32) 3901 [.reg 3900, .reg 3899, .reg 3898]),
  (none,.alu (.setp .eq 16 true) 3902 [.reg 4, .imm 0]),
  (none,.alu (.mulWide 32 true) 3903 [.reg 3901, .imm 1792]),
  (none,.alu (.add 64) 3904 [.reg 3897, .reg 3903]),
  (some (3902,true),.bra 5392)]

def lead (L : Nat) := if L = 4 then lead4 else lead7
def guard (L : Nat) := if L = 4 then guard4 else guard7
def init (L : Nat) := if L = 4 then init4 else init7
def clear (L : Nat) := if L = 4 then clear4 else clear7
def beginLoop (L : Nat) := if L = 4 then beginLoop4 else beginLoop7
def index (L : Nat) := if L = 4 then index4 else index7
def before (L : Nat) := if L = 4 then before4 else before7
def wipe (L : Nat) := if L = 4 then wipe4 else wipe7
def base (L : Nat) := if L = 4 then base4 else base7
def advance (L : Nat) := if L = 4 then advance4 else advance7
def repeatK (L : Nat) := if L = 4 then repeatK4 else repeatK7
def addressDst (L : Nat) := if L = 4 then addressDst4 else addressDst7

abbrev words := Switch.words
abbrev bytes := Switch.bytes
abbrev depot := Switch.depot

def ringReg (L : Nat) := if L = 4 then 16 else 15
def countReg (L : Nat) := if L = 4 then 69 else 77
def roundReg (L i : Nat) := (if L = 4 then 75+63*i else 83+69*i)
def atEmit (L i : Nat) := if L = 4 then 131+78*i else 139+90*i
def lastReg (L : Nat) := if L = 4 then 1020 else 1118
def lastPC (L : Nat) := if L = 4 then 1301 else 1489
def lastX (L : Nat) := if L = 4 then 1016 else 1111
def stride (L : Nat) := if L = 4 then 63 else 69

def center (L r z : Nat) : Code :=
  let c := countReg L
  [(none,.ld .weak (.sp .global) 8 [r] (.disp (c-4) 64 (8*z))),
   (none,.alu (.setp .gt 64 true) (r+1) [.reg r,.reg (c-2)]),
   (none,.alu .selp (r+2) [.reg (c-3),.imm 0,.reg (r+1)]),
   (none,.alu (.sub 64) (r+3) [.reg r,.reg (r+2)])]

def conditionalQ (r d pc a j : Nat) : Code :=
  [(some (d+51,true),.bra pc),(none,.ld .weak (.sp .global) 8 [d+a] (.disp r 64 (8*j)))]

def emit (L d pc : Nat) (last : Bool) : Code :=
  let r := ringReg L
  [(none,Instr.alu .mov (d+50) [.imm 0]),(none,.alu (.not 1) (d+51) [.reg (d+11)]),
    (none,.alu .mov (d+52) [.reg (d+50)])] ++
  conditionalQ r d (pc+5) 52 0 ++ conditionalQ r d (pc+7) 50 1 ++
  [(none,.alu .mov (d+53) [.imm 0]),(none,.alu .mov (d+54) [.reg (d+53)])] ++
  conditionalQ r d (pc+11) 54 2 ++ conditionalQ r d (pc+13) 53 3 ++
  (if L = 4 then [] else
    [(none,Instr.alu .mov (d+55) [.imm 0]),(none,.alu .mov (d+56) [.reg (d+55)])] ++
    conditionalQ r d (pc+17) 56 4 ++ conditionalQ r d (pc+19) 55 5 ++
    [(none,.alu .mov (d+57) [.imm 0])] ++
    (if last then [(none,Instr.alu .mov (d+58) [.reg (d+57)])] else []) ++
    conditionalQ r d (pc+(if last then 23 else 22)) (if last then 58 else 57) 6)

def modReg (last : Bool) (j : Nat) :=
  match j with
  | 0 => 52 | 1 => 50 | 2 => 54 | 3 => 53 | 4 => 56 | 5 => 55 | _ => if last then 58 else 57

def order (L : Nat) : List Nat := if L = 4 then [3,1,0,2] else [6,4,2,0,1,3,5]
def position (L j : Nat) :=
  if L = 4 then if j = 0 then 2 else if j = 1 then 1 else if j = 2 then 3 else 0
  else if j = 0 then 3 else if j = 1 then 4 else if j = 2 then 2 else
       if j = 3 then 5 else if j = 4 then 1 else if j = 5 then 6 else 0

def result (L d j : Nat) (late : Bool) :=
  d+(if L = 4 then 55 else 58)+position L j+(if late && position L j != 0 then 4 else 0)

def plus (L d j : Nat) (late : Bool) : Guard Reg × Instr Reg :=
  (none,.alu (.add 64) (result L d j late) [.reg (d+modReg false j),.reg (d+13)])

def adds (L d : Nat) := (order L).map (fun j => plus L d j false)

def startCol (L i : Nat) :=
  let d := roundReg L i
  let pc := atEmit L i
  [(some (countReg L+1,true),Instr.bra pc)] ++ center L (d-4) i ++
  rounding d (d-1) (countReg L) pc ++ emit L d pc false

def col (L i : Nat) := startCol L i ++ adds L (roundReg L i)

def delayed (L : Nat) :=
  let d := roundReg L 14
  [plus L d (L-1) true] ++ center L (lastX L-3) 15 ++
  (order L).tail.map (fun j => plus L d j true)

def special (L : Nat) :=
  startCol L 14 ++ delayed L ++ [(some (countReg L+1,true),.bra (lastPC L))] ++
  rounding (lastReg L) (lastX L) (countReg L) (lastPC L) ++ emit L (lastReg L) (lastPC L) true

def digitBase (L : Nat) := if L = 4 then 1075 else 14
def zeroReg (L : Nat) := if L = 4 then 1076 else 1175
def slot (L j i : Nat) := result L (roundReg L i) j (decide (i = 14))
def write (L i r : Nat) : Code := [(none,.st .weak (.sp .local) 8 (.disp (digitBase L) 64 (8*i)) [.reg r])]
def saveRow (L j : Nat) :=
  let t := (if L = 4 then 1077 else 1177)+j
  unroll (fun i => write L (16*j+i) (slot L j i)) 0 15 ++
  [(none,.alu (.add 64) t [.reg (lastReg L+modReg true j),.reg (lastReg L+13)])] ++
  write L (16*j+15) t

def storeDigits (L : Nat) : Code :=
  (if L = 4 then [(none,Instr.alu (.add 64) 1075 [.reg 3,.imm 2048]),
    (none,.alu .mov 1076 [.imm 0])] else []) ++
  unroll (saveRow L) 0 L ++ unroll (fun i => write L i (zeroReg L)) (16*L) (16*L)

def columns (L : Nat) := unroll (col L) 0 14 ++ special L ++ storeDigits L
def tower (L : Nat) := base L ++ Mac.code L ++ advance L
def copyStart (L : Nat) : Code := if L = 4 then
  [(none,.alu (.add 64) 3577 [.reg 3,.imm 1024]),(none,.alu (.add 64) 3578 [.reg 3,.imm 0])] else []
def loadReg (L : Nat) := if L = 4 then 3579 else 3671
def fromReg (L : Nat) := if L = 4 then 3578 else 12
def toReg (L : Nat) := if L = 4 then 3577 else 13
def perm (L i : Nat) := if i < 16*L then i else words L-1-(i-16*L)
def loadSum (L i : Nat) : Code := [(none,.ld .weak (.sp .local) 8 [loadReg L+i]
  (.disp (fromReg L) 64 (8*perm L i)))]
def writeSum (L i : Nat) : Code := [(none,.st .weak (.sp .local) 8 (.disp (toReg L) 64 (8*i))
  [.reg (loadReg L+perm L i)])]
def copy (L : Nat) := copyStart L ++ unroll (loadSum L) 0 (words L) ++ unroll (writeSum L) 0 (words L)
def loop (L : Nat) :=
  index L ++ columns L ++ before L ++ wipe L ++ tower L ++ copy L ++ repeatK L

def destReg (L : Nat) := if L = 4 then 3716 else 3904
def prime (L j : Nat) := destReg L+1+65*j+(if j=0 then 0 else 2)
def plusReg (L j z : Nat) := destReg L+1+65*j+4*z+(if j ≠ 0 ∧ z = 0 then 1 else 2)
def loadQ (L j : Nat) : Code := [(none,.ld .weak (.sp .global) 8 [prime L j] (.disp (ringReg L) 64 (8*j)))]
def testSum (L j z : Nat) : Code :=
  let i := 16*j+z
  let d := plusReg L j z
  let d' := destReg L+1+65*j+4*z+3
  (if j = 0 ∧ z = 0 then loadQ L j else []) ++
  [(none,.ld .weak (.sp .global) 8 [d-1] (.disp (destReg L) 64 (8*i))),
   (none,.alu (.add 64) d [.reg (loadReg L+i),.reg (d-1)])] ++
  (if j ≠ 0 ∧ z = 0 then loadQ L j else []) ++
  [(none,.alu (.setp .lt 64 false) d' [.reg d,.reg (prime L j)]),
   (none,.alu .selp (d'+1) [.imm 0,.reg (prime L j),.reg d'])]
def reduceSum (L i : Nat) : Code :=
  let a := 16*L-1-i
  [(none,.alu (.sub 64) (loadReg L+a)
    [.reg (plusReg L (a/16) (a%16)),.reg (destReg L+1+65*(a/16)+4*(a%16)+4)])]
def wipeSum (L i : Nat) : Code :=
  let r := loadReg L+words L-1
  [(none,.alu .mov (r-i) [if i=0 then .imm 0 else .reg r])]
def online (L : Nat) := unroll (fun j => unroll (testSum L j) 0 16) 0 L ++
  unroll (reduceSum L) 0 (16*L) ++ unroll (wipeSum L) 0 (16*L)
def storeAt (L i : Nat) : Code :=
  [(none,.st .weak (.sp .global) 8 (.disp (destReg L) 64 (8*i)) [.reg (loadReg L+perm L i)])]
def stores (L : Nat) := unroll (storeAt L) 0 (words L) ++ [(none,.exit),(none,.exit)]
def finish (L : Nat) := addressDst L ++ online L ++ stores L
def mainBody (L : Nat) := guard L ++ init L ++ clear L ++ beginLoop L ++ loop L ++ finish L
def program (L : Nat) := lead L ++ mainBody L
def kernel (L : Nat) : KDecoded :=
  let name := if L = 4 then "_ZN6explut2pe7executeINS0_2PEILi4ELi24EE8peHelperEEEvT_i"
              else "_ZN6explut2pe7executeINS0_2PEILi7ELi126EE8peHelperEEEvT_i"
  let localName := if L = 4 then "__local_depot5" else "__local_depot19"
  { body := program L, sregs := [.ntid .x,.ctaid .x,.tid .x],
    V := ⟨[⟨name ++ "_param_0", .param, 262144, 40, 8, []⟩,
           ⟨name ++ "_param_1", .param, 524288, 4, 4, []⟩,
           ⟨localName, .local, depot, 3*bytes L, 8, []⟩]⟩,
    ext := none, dirs := [], peers := false, paired := false, warned := {} }

end Helper
end ExpLUT

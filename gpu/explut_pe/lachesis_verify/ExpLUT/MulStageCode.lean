import ExpLUT.PointFour
import ExpLUT.PointSeven
import ExpLUT.MulSuccess

/-! The shared suffix of each outer peMul iteration, starting immediately after the digit-conversion loop. The final branch either repeats the reduction or falls through to the inverse transform. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives)


open Switch (words bytes depot)
structure Move where
  start : Nat
  dest : Nat
  reset : Bool

def Move.reg (m : Move) (i : Nat) := m.start+i+(if m.reset ∧ i ≠ 0 then 1 else 0)
def Move.get (m : Move) (i : Nat) : Code :=
  [(none,.ld .weak (.sp .local) 8 [m.reg i] (.disp 10 64 (8*i)))]
def Move.put (m : Move) (i : Nat) : Code :=
  [(none,.st .weak (.sp .local) 8 (.disp m.dest 64 (8*i)) [.reg (m.reg i)])]
def Move.code (m : Move) (n : Nat) :=
  m.get 0 ++ (if m.reset then [(none,Instr.alu .mov (m.start+1) [.imm 0])] else []) ++
  unroll m.get 1 (n-1) ++ unroll m.put 0 n

def dcCopy (L : Nat) : Move := if L=4 then ⟨701,12,true⟩ else ⟨550,13,true⟩
def fwdCopy : Move := ⟨1460,14,true⟩
def accCopy : Move := ⟨2073,12,false⟩
def repeatPC (L : Nat) := if L=4 then 115 else 54
def startPC (L : Nat) := if L=4 then 712 else 613
def zeroPC (L : Nat) := if L=4 then 969 else 1062
def fwdPC (L : Nat) := if L=4 then 976 else 1069
def pointPC := 2225
def clearPC := 2218
def setup (L : Nat) : ProductNTT.Spec := ⟨L,false⟩
def ctr (L : Nat) := (setup L).reg .j
def predR (L : Nat) := if L=4 then 1514 else 1459
def fwdBase (L : Nat) := if L=4 then 2048 else 3696
def clear (r d n pc : Nat) : Code := [
  (none,.alu (.shl 64) d [.reg r,.imm 3]),
  (none,.alu (.add 64) (d+1) [.reg 10,.reg d]),
  (none,.alu .mov (d+2) [.imm 0]),
  (none,.st .weak (.sp .local) 4 (.disp (d+1) 64 0) [.reg (d+2),.reg (d+2)]),
  (none,.alu (.add 64) r [.reg r,.imm 1]),
  (none,.alu (.setp .lt 64 false) (d+3) [.reg r,.imm n]),
  (some (d+3,true),.bra pc)]

def fwdClear (L : Nat) := clear ((dcCopy L).start+1) (ctr L-2) (words L) (zeroPC L)
def pointClear := clear 1461 1686 224 clearPC
def fwdStart (L : Nat) : Code :=
  let d := (setup L).first-3
  [(none,.alu (.mulWide 32 true) d [.reg (ctr L),.imm 128]),
   (none,.alu (.add 64) (d+1) [.reg (dcCopy L).dest,.reg d]),
   (none,.alu (.add 64) (d+2) [.reg 10,.reg d])]
def fwdNext (L : Nat) : Code := [
  (none,.alu (.add 32) (ctr L) [.reg (ctr L),.imm 1]),
  (none,.alu (.setp .lt 32 false) (predR L) [.reg (ctr L),.imm L]),
  (some (predR L,true),.bra (fwdPC L))]
def forward (L : Nat) := fwdStart L ++ (ProductNTT.code (setup L) ++ fwdNext L)
def grab (i : Nat) : Code :=
  [(none,.ld .weak (.sp .local) 8 [1515+i] (.disp 10 64 (8*((63-i : Nat) : Int))))]
def row4 : Code := [
  (none,.alu (.mulLo 64) 1579 [.reg 110,.imm 24576]),
  (none,.alu (.add 64) 1580 [.reg 13,.reg 1579]),
  (none,.alu (.mulWide 32 true) 1581 [.reg 112,.imm 1024]),
  (none,.alu (.add 64) 1582 [.reg 1580,.reg 1581])]
def row7 : Code := [
  (none,.alu (.mulWide 32 true) 1690 [.reg 1688,.imm 8]),
  (none,.alu (.add 64) 1691 [.reg 21,.reg 1690]),
  (none,.alu (.mulWide 32 true) 1692 [.reg 1688,.imm 128]),
  (none,.alu (.add 64) 1693 [.reg 12,.reg 1692]),
  (none,.ld .weak (.sp .local) 8 [1694] (.disp 1693 64 0)),
  (none,.alu (.add 64) 1695 [.reg 14,.reg 1692]),
  (none,.alu (.mulLo 64) 1696 [.reg 50,.imm 75264]),
  (none,.alu (.add 64) 1697 [.reg 15,.reg 1696]),
  (none,.alu (.mulLo 64) 1698 [.reg 1685,.imm 1792]),
  (none,.alu (.add 64) 1699 [.reg 1697,.reg 1698]),
  (none,.alu (.add 64) 1700 [.reg 1699,.reg 1692])]
def pointNext : Code := [
  (none,.alu (.add 32) 1688 [.reg 1688,.imm 1]),
  (none,.alu (.setp .ne 32 true) 2072 [.reg 1688,.imm 7]),
  (some (2072,true),.bra pointPC)]
def pointLoop := row7 ++ Point.tower7 ++ pointNext
def largeStart := fwdCopy.code 224 ++ [(none,Instr.alu (.cvt 64 32 true) 1685 [.reg 51])]
def small := unroll grab 0 64 ++ row4 ++ unroll Point.tower4 0 4
def large := largeStart ++ pointClear ++ pointLoop ++ accCopy.code 224
def kreg (L : Nat) := if L=4 then 112 else 51
def kflag (L : Nat) := if L=4 then 2874 else 2297
def repeatK (L : Nat) : Code := [
  (none,.alu (.add 32) (kreg L) [.reg (kreg L),.imm 1]),
  (none,.alu (.setp .lt 32 false) (kflag L) [.reg (kreg L),.imm (6*L)]),
  (some (kflag L,true),.bra (repeatPC L))]
def point (L : Nat) := if L=4 then small else large
def stage (L : Nat) := (dcCopy L).code (words L) ++ fwdClear L ++ forward L ++ point L ++ repeatK L
def kernel (L : Nat) (before : Code) := MulTail.kernel L (before ++ stage L)

end MulStage
end ExpLUT

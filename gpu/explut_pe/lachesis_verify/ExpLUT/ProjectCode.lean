import ExpLUT.ProjectMath

/-! The unrolled projection column of the four-limb peMul entry. The first drop under each modulus computes a sign shared by the other drops. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


def qreg (j : Nat) := if j=0 then 111 else 142+11*j
def start (n : Nat) := if n=0 then 229 else if n=1 then 378 else if n=2 then 506 else 613
def vr (n j : Nat) := if n=0 then 151+11*j else start (n-1)+22+21*j
def base (n j : Nat) := start n+1+21*j+(if j=0 then 0 else 1)
def off (n j : Nat) := 4288+128*(7-n)+16*j
def read (d a off : Nat) : Guard Reg × Instr Reg :=
  (none,.ld .weak (.sp .global) 8 [d] (.disp a 64 off))
def load (a v : Nat) := Access.read (.sp .global) 8 a v

def lead : Code := [
  (none,.alu (.mulWide 32 true) 142 [.reg 135,.imm 8]),
  (none,.alu (.add 64) 143 [.reg 128,.reg 142]),
  read 144 143 0]
def first := lead ++ Switch.mulCode 145 144 140 141 111
def scale (j : Nat) :=
  let d := 141+11*j
  [read d 139 (16*j),read (d+1) 19 (8*j),read (d+2) 139 (16*j+8),read (d+3) 143 (128*j)] ++
    Switch.mulCode (d+4) (d+3) d (d+2) (d+1)
def weigh := first ++ unroll scale 1 7

def minusCode (d x t r q off : Nat) : Code := [
  read d 19 off,read (d+1) 19 (off+8),
  (none,.alu (.rem 64 false) (d+2) [.reg r,.reg q]),
  (none,.alu (.rem 64 false) (d+3) [.reg t,.reg q]),
  (none,.alu (.add 64) (d+4) [.reg x,.reg q]),
  (none,.alu (.sub 64) (d+5) [.reg (d+4),.reg (d+2)]),
  (none,.alu (.setp .lt 64 false) (d+6) [.reg (d+5),.reg q]),
  (none,.alu .selp (d+7) [.imm 0,.reg q,.reg (d+6)]),
  (none,.alu (.sub 64) (d+8) [.reg (d+5),.reg (d+7)])]
def closing (b d q c : Nat) : Code := [
  (none,.alu .selp b [.reg (d+3),.imm 0,.reg c]),
  (none,.alu (.add 64) (b+1) [.reg (d+8),.reg b]),
  (none,.alu (.setp .lt 64 false) (b+2) [.reg (b+1),.reg q]),
  (none,.alu .selp (b+3) [.imm 0,.reg q,.reg (b+2)]),
  (none,.alu (.sub 64) (b+4) [.reg (b+1),.reg (b+3)])] ++
    Switch.mulCode (b+5) (b+4) d (d+1) q
def step (n j : Nat) :=
  let d := base n j
  let k := 7-n
  minusCode d (vr n j) (qreg k) (vr n k) (qreg j) (off n j) ++
    (if j=0 then [(none,Instr.alu (.setp .lt 64 false) (d+9) [.reg (start n),.reg (vr n k)])] else []) ++
    closing (start n+11+21*j) d (qreg j) (start n+10)
def row (n : Nat) : Code :=
  [(none,.alu (.shr 64 false) (start n) [.reg (qreg (7-n)),.imm 1])] ++
    step n 0 ++ unroll (step n) 1 (6-n)
def finish : Code := [
  (none,.alu (.add 64) 699 [.reg 10,.reg 142]),
  (none,.st .weak (.sp .local) 8 (.disp 699 64 0) [.reg 635]),
  (none,.st .weak (.sp .local) 8 (.disp 699 64 128) [.reg 656]),
  (none,.st .weak (.sp .local) 8 (.disp 699 64 256) [.reg 677]),
  (none,.st .weak (.sp .local) 8 (.disp 699 64 384) [.reg 698]),
  (none,.alu (.add 32) 135 [.reg 135,.imm 1]),
  (none,.alu (.setp .ne 32 true) 700 [.reg 135,.imm 16]),
  (some (700,true),.bra 147)]
def body := weigh ++ (unroll row 0 4 ++ finish)
def program := body ++ MulStage.startTail 4

def Column.weightPre (p : Column) (j : Nat) := p.scaleBy j * B / p.modulus j
def Column.scalar (p : Column) (i j : Nat) := load (p.poly+8*i+128*j) (p.raw j i)
def Column.readAt (p : Column) (i j : Nat) :=
  [load (p.factors+16*j) (p.scaleBy j),load (p.ring+8*j) (p.modulus j),
    load (p.factors+16*j+8) (p.weightPre j),p.scalar i j]
def Column.scales (p : Column) (i : Nat) := [p.scalar i 0] ++ unroll (p.readAt i) 1 7
def Column.inverses (p : Column) (n j : Nat) :=
  let w := p.inv (7-n) j
  [load (p.ring+off n j) w,load (p.ring+off n j+8) (w*B/p.modulus j)]
def Column.pass (p : Column) (n : Nat) := p.inverses n 0 ++ unroll (p.inverses n) 1 (6-n)
def Column.writeAt (p : Column) (i j : Nat) :=
  [Access.localWord (depot+8*i+128*j) (p.value i 4 j)]
def Column.iter (p : Column) (i : Nat) :=
  p.scales i ++ (unroll p.pass 0 4 ++ unroll (p.writeAt i) 0 4)
def Column.trace (p : Column) := unroll p.iter 0 16

def Column.Fixed (p : Column) (s : S) :=
  p.work.Start s ∧ s.regs 111 = some (p.modulus 0) ∧ s.regs 128 = some p.poly ∧
    s.regs 139 = some p.factors ∧ s.regs 140 = some (p.scaleBy 0) ∧ s.regs 141 = some (p.weightPre 0)
def Column.At (p : Column) (s : S) (i : Nat) :=
  p.Fixed s ∧ s.regs 135 = some i
def Column.Low (p : Column) (s : S) (i : Nat) :=
  p.At s i ∧ s.regs 142 = some (8*i) ∧ s.regs 143 = some (p.poly+8*i)
def Column.State (p : Column) (s : S) (i n : Nat) :=
  p.Low s i ∧ (∀ j < 8, s.regs (qreg j) = some (p.modulus j)) ∧
  ∀ j < 8-n, s.regs (vr n j) = some (p.value i n j)

end Projection
end ExpLUT

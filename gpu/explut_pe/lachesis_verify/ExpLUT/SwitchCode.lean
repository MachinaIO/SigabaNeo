import ExpLUT.SwitchGates

/-! Exact instruction template and ordered mathematical trace of peSwitch.
The entry uses 32 lanes, four packed arguments and one private depot. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace Switch


def depot : Nat := 786432
def words (L : Nat) := 32*L
def bytes (L : Nat) := 256*L
def scratch (L : Nat) := depot+bytes L

structure Lane where
  L : Nat
  ring : Nat
  src : Nat
  dst : Nat
  k : Nat
  count : Nat
  i : Nat
  q : Nat → Nat
  root : Nat → Nat
  scale : Nat → Nat
  x : Nat → Nat → Nat

def Lane.tower (p : Lane) (j : Nat) : Tower :=
  ⟨p.q j,p.root j,p.scale j,p.k,p.x j⟩

def Lane.offset (p : Lane) := p.i * bytes p.L

def Lane.output (p : Lane) (j : Nat) :=
  if j < 16*p.L then (p.tower (j/16)).aut (j%16) else 0

def Lane.slotAddr (p : Lane) (i : Nat) := scratch p.L + 8*sourceSlot i 16 p.k

def Lane.ptr (p : Lane) (j r : Nat) :=
  if r = 8 then depot+128*j else
  if r = 15 then p.ring+512*j else
  if r = 184 then p.src+p.offset+64+128*j else
  if r = 186 then p.ring+16*j else
  if r = 187 then p.ring+8*j else
  if r = 188 then scratch p.L else
  p.slotAddr ((r-31)/10)

structure Lane.Ready (p : Lane) : Prop where
  shape : p.L = 4 ∨ p.L = 7
  active : p.i < p.count
  count : p.count < 2^31
  ring : p.ring + 1056*p.L ≤ B
  src : p.src + p.offset + bytes p.L ≤ B
  dst : p.dst + p.offset + bytes p.L ≤ B
  good : ∀ j < p.L, (p.tower j).Good

def Lane.args (p : Lane) := [
  Access.read (.sp .param) 4 524288 p.count,
  .read (.sp .param) 4 262168 p.k,
  .read (.sp .param) 8 262152 p.src,
  .read (.sp .param) 8 262144 p.ring]

def unroll {α : Type} (f : Nat → List α) (i : Nat) : Nat → List α
  | 0 => []
  | k+1 => f i ++ unroll f (i+1) k

def clearAt (i : Nat) := [Access.localPair 4 (depot+8*i) 0 0]

def Lane.roundAt (p : Lane) (j : Nat) := events p.L (p.ptr j) (p.tower j) (gates p.L)

def Lane.readAt (p : Lane) (i : Nat) := [Access.read (.sp .local) 8 (depot+8*i) (p.output i)]

def Lane.storeAt (p : Lane) (i : Nat) := [Access.write (p.dst+p.offset+8*i) (p.output i)]

def Lane.final (p : Lane) := Access.read (.sp .param) 8 262160 p.dst ::
  (unroll p.readAt 0 (words p.L) ++ unroll p.storeAt 0 (words p.L))

def Lane.trace (p : Lane) :=
  p.args ++ (unroll clearAt 0 (words p.L) ++ (unroll p.roundAt 0 p.L ++ p.final))

def exitPC (L : Nat) := 1685 + 2*words L

def head (L : Nat) : Code := [
  (none,.alu .mov 3 [.imm depot]),
  (none,.ld .weak (.sp .param) 4 [4] (.imm 524288)),
  (none,.ld .weak (.sp .param) 4 [5] (.imm 262168)),
  (none,.ld .weak (.sp .param) 8 [6] (.imm 262152)),
  (none,.ld .weak (.sp .param) 8 [7] (.imm 262144)),
  (none,.alu (.add 64) 8 [.reg 3,.imm 0]),
  (none,.alu (.add 64) 9 [.reg 3,.imm (bytes L)]),
  (none,.alu .mov 10 [.reg 0]),
  (none,.alu .mov 11 [.reg 1]),
  (none,.alu .mov 12 [.reg 2]),
  (none,.alu (.madLo 32) 13 [.reg 11,.reg 10,.reg 12]),
  (none,.alu (.setp .ge 32 true) 14 [.reg 13,.reg 4]),
  (some (14,true),.bra (exitPC L))]

def start : Code := [
  (none,.alu .mov 15 [.reg 7]),
  (none,.alu .mov 16 [.reg 6]),
  (none,.alu (.cvt 64 32 true) 17 [.reg 13]),
  (none,.alu (.cvt 64 32 true) 18 [.reg 5]),
  (none,.alu .mov 19 [.imm 0]),
  (none,.alu .mov 20 [.reg 8]),
  (none,.alu .mov 21 [.reg 19])]

def clear (L : Nat) : Code := [
  (none,.st .weak (.sp .local) 4 (.disp 20 64 0) [.reg 19,.reg 19]),
  (none,.alu (.add 64) 20 [.reg 20,.imm 8]),
  (none,.alu (.add 32) 21 [.reg 21,.imm 1]),
  (none,.alu (.setp .lt 32 false) 22 [.reg 21,.imm (words L)]),
  (some (22,true),.bra 20)]

def firstSlot : Code := [
  (none,.alu .mov 23 [.imm 134217728]),
  (none,.alu (.bfind 32 false true) 24 [.reg 23]),
  (none,.alu .mov 25 [.imm 64]),
  (none,.alu (.sub 32) 26 [.reg 25,.reg 24]),
  (none,.alu (.shr 64 false) 27 [.reg 18,.imm 1]),
  (none,.alu (.brev 64) 28 [.reg 27]),
  (none,.alu (.shr 64 false) 29 [.reg 28,.reg 26]),
  (none,.alu (.shl 64) 30 [.reg 29,.imm 3]),
  (none,.alu (.add 64) 31 [.reg 9,.reg 30])]

def otherSlot (i : Nat) : Code :=
  let d := 22+10*i
  [(none,.alu .mov d [.imm (AluOp.apply (.brev 64) [i])]),
   (none,.alu (.shr 64 false) (d+1) [.reg d,.reg 26]),
   (none,.alu (.shl 64) (d+2) [.reg (d+1),.imm 1]),
   (none,.alu (.or 64) (d+3) [.reg (d+2),.imm 1]),
   (none,.alu (.mulLo 64) (d+4) [.reg (d+3),.reg 18]),
   (none,.alu (.shr 64 false) (d+5) [.reg (d+4),.imm 1]),
   (none,.alu (.brev 64) (d+6) [.reg (d+5)]),
   (none,.alu (.shr 64 false) (d+7) [.reg (d+6),.reg 26]),
   (none,.alu (.shl 64) (d+8) [.reg (d+7),.imm 3]),
   (none,.alu (.add 64) (d+9) [.reg 9,.reg (d+8)])]

def bases (L : Nat) : Code := [
  (none,if L = 4 then .alu (.shl 64) 182 [.reg 17,.imm 10]
        else .alu (.mulLo 64) 182 [.reg 17,.imm (bytes L)]),
  (none,.alu (.add 64) 183 [.reg 16,.reg 182]),
  (none,.alu (.add 64) 184 [.reg 183,.imm 64]),
  (none,.alu .mov 185 [.imm 0]),
  (none,.alu .mov 186 [.reg 15]),
  (none,.alu .mov 187 [.reg 15])]

def setup (L : Nat) := firstSlot ++ unroll otherSlot 1 15 ++ bases L

def advance (L : Nat) : Code := [
  (none,.alu (.add 64) 187 [.reg 187,.imm 8]),
  (none,.alu (.add 64) 186 [.reg 186,.imm 16]),
  (none,.alu (.add 64) 184 [.reg 184,.imm 128]),
  (none,.alu (.add 64) 8 [.reg 8,.imm 128]),
  (none,.alu (.add 32) 185 [.reg 185,.imm 1]),
  (none,.alu (.setp .lt 32 false) 1647 [.reg 185,.imm L]),
  (none,.alu .mov 15 [.reg (nextPtr L)]),
  (some (1647,true),.bra 190)]

def loop (L : Nat) : Code :=
  (none,.alu (.add 64) 188 [.reg 3,.imm (bytes L)]) ::
  (body L 189 (gates L) ++ advance L)

def reload (i : Nat) : Code :=
  [(none,.ld .weak (.sp .local) 8 [1651+i] (.disp 1650 64 (8*i)))]

def store (L i : Nat) : Code :=
  [(none,.st .weak (.sp .global) 8 (.disp (1651+words L) 64 (8*i)) [.reg (1651+i)])]

def finish (L : Nat) : Code :=
  [(none,.ld .weak (.sp .param) 8 [1648] (.imm 262160)),
   (none,.alu .mov 1649 [.reg 1648]),
   (none,.alu (.add 64) 1650 [.reg 3,.imm 0])] ++
  unroll reload 0 (words L) ++
  [(none,.alu (.add 64) (1651+words L) [.reg 1649,.reg 182])] ++
  unroll (store L) 0 (words L) ++ [(none,.exit),(none,.exit)]

def code (L : Nat) := head L ++ start ++ clear L ++ setup L ++ loop L ++ finish L

def kernel (L : Nat) : KDecoded :=
  let name := if L = 4 then "_ZN6explut2pe7executeINS0_2PEILi4ELi24EE8peSwitchEEEvT_i"
              else "_ZN6explut2pe7executeINS0_2PEILi7ELi126EE8peSwitchEEEvT_i"
  let localName := if L = 4 then "__local_depot1" else "__local_depot15"
  { body := code L, sregs := [.ntid .x,.ctaid .x,.tid .x],
    V := ⟨[⟨name ++ "_param_0", .param, 262144, 32, 8, []⟩,
           ⟨name ++ "_param_1", .param, 524288, 4, 4, []⟩,
           ⟨localName, .local, depot, bytes L+128, 16, []⟩]⟩,
    ext := none, dirs := [], peers := false, paired := false, warned := {} }

def rank (pc : Nat) := if pc = 20 then 0 else Checked.credit 190 191 pc

end Switch
open Switch

theorem switch_code {L : Nat} (shape : L = 4 ∨ L = 7) :
    (code L).drop 20 = clear L ++ (setup L ++ (loop L ++ finish L)) ∧
    (code L).drop 190 = loop L ++ finish L ∧
    (code L)[exitPC L]? = some (none,.exit) ∧
    Checked.ranked Switch.rank (code L) = true := by
  rcases shape with rfl|rfl <;> refine ⟨by rfl,by rfl,by rfl,by decide +kernel⟩

#print axioms switch_code
end ExpLUT

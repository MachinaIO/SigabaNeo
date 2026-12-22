import ExpLUT.InitABI

/-! Static decoded prefixes up to (and excluding) the first branch.
The register lists include the depot conversion and every ABI destination. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def Mode.prologue : Mode → Code
  | ⟨.setup,false⟩ => [
    (none,.alu (.mov) 3 [.imm 786432]),
    (none,.alu (.sub 64) 4 [.reg 3,.imm 0]),
    (none,.alu (.setp .lt 64 false) 5 [.reg 4,.imm 16777216]),
    (none,.alu (.selp) 6 [.reg 4,.imm 2147483648,.reg 5]),
    (none,.alu (.add 64) 7 [.reg 6,.imm 17592186044416]),
    (none,.ld .weak (.sp .param) 4 [8] (.imm 524288)),
    (none,.ld .weak (.sp .param) 8 [9] (.imm 262168)),
    (none,.ld .weak (.sp .param) 8 [10] (.imm 262160)),
    (none,.ld .weak (.sp .param) 8 [11] (.imm 262152)),
    (none,.ld .weak (.sp .param) 8 [12] (.imm 262144)),
    (none,.alu (.add 64) 13 [.reg 3,.imm 1024]),
    (none,.alu (.add 64) 14 [.reg 3,.imm 3072]),
    (none,.alu (.add 64) 15 [.reg 3,.imm 4096]),
    (none,.alu (.mov) 16 [.reg 12]),
    (none,.alu (.mov) 17 [.reg 11]),
    (none,.alu (.mov) 18 [.reg 10]),
    (none,.alu (.mov) 19 [.reg 9]),
    (none,.alu (.mov) 20 [.reg 0]),
    (none,.alu (.mov) 21 [.reg 1]),
    (none,.alu (.mov) 22 [.reg 2]),
    (none,.alu (.madLo 32) 23 [.reg 21,.reg 20,.reg 22]),
    (none,.alu (.setp .ge 32 true) 24 [.reg 23,.reg 8])]
  | ⟨.setup,true⟩ => [
    (none,.alu (.mov) 3 [.imm 786432]),
    (none,.alu (.sub 64) 4 [.reg 3,.imm 0]),
    (none,.alu (.setp .lt 64 false) 5 [.reg 4,.imm 16777216]),
    (none,.alu (.selp) 6 [.reg 4,.imm 2147483648,.reg 5]),
    (none,.alu (.add 64) 7 [.reg 6,.imm 17592186044416]),
    (none,.ld .weak (.sp .param) 4 [8] (.imm 524288)),
    (none,.ld .weak (.sp .param) 8 [9] (.imm 262168)),
    (none,.ld .weak (.sp .param) 8 [10] (.imm 262160)),
    (none,.ld .weak (.sp .param) 8 [11] (.imm 262152)),
    (none,.ld .weak (.sp .param) 8 [12] (.imm 262144)),
    (none,.alu (.add 64) 13 [.reg 3,.imm 1792]),
    (none,.alu (.add 64) 14 [.reg 3,.imm 5376]),
    (none,.alu (.add 64) 15 [.reg 3,.imm 7168]),
    (none,.alu (.mov) 16 [.reg 12]),
    (none,.alu (.mov) 17 [.reg 11]),
    (none,.alu (.mov) 18 [.reg 9]),
    (none,.alu (.mov) 19 [.reg 0]),
    (none,.alu (.mov) 20 [.reg 1]),
    (none,.alu (.mov) 21 [.reg 2]),
    (none,.alu (.madLo 32) 22 [.reg 20,.reg 19,.reg 21]),
    (none,.alu (.setp .ge 32 true) 23 [.reg 22,.reg 8])]
  | ⟨.companion,false⟩ => [
    (none,.alu (.mov) 3 [.imm 786432]),
    (none,.ld .weak (.sp .param) 4 [4] (.imm 524288)),
    (none,.ld .weak (.sp .param) 8 [5] (.imm 262168)),
    (none,.ld .weak (.sp .param) 8 [6] (.imm 262160)),
    (none,.ld .weak (.sp .param) 8 [7] (.imm 262152)),
    (none,.ld .weak (.sp .param) 8 [8] (.imm 262144)),
    (none,.alu (.add 64) 9 [.reg 3,.imm 1024]),
    (none,.alu (.add 64) 10 [.reg 3,.imm 1024]),
    (none,.alu (.add 64) 11 [.reg 3,.imm 1024]),
    (none,.alu (.add 64) 12 [.reg 3,.imm 1024]),
    (none,.alu (.add 64) 13 [.reg 3,.imm 2048]),
    (none,.alu (.add 64) 14 [.reg 3,.imm 2176]),
    (none,.alu (.add 64) 15 [.reg 3,.imm 3200]),
    (none,.alu (.add 64) 16 [.reg 3,.imm 4224]),
    (none,.alu (.add 64) 17 [.reg 3,.imm 5248]),
    (none,.alu (.add 64) 18 [.reg 3,.imm 6272]),
    (none,.alu (.mov) 19 [.reg 8]),
    (none,.alu (.mov) 20 [.reg 7]),
    (none,.alu (.mov) 21 [.reg 6]),
    (none,.alu (.mov) 22 [.reg 0]),
    (none,.alu (.mov) 23 [.reg 1]),
    (none,.alu (.mov) 24 [.reg 2]),
    (none,.alu (.madLo 32) 25 [.reg 23,.reg 22,.reg 24]),
    (none,.alu (.setp .ge 32 true) 26 [.reg 25,.reg 4])]
  | ⟨.companion,true⟩ => [
    (none,.alu (.mov) 3 [.imm 786432]),
    (none,.ld .weak (.sp .param) 4 [4] (.imm 524288)),
    (none,.ld .weak (.sp .param) 8 [5] (.imm 262168)),
    (none,.ld .weak (.sp .param) 8 [6] (.imm 262160)),
    (none,.ld .weak (.sp .param) 8 [7] (.imm 262152)),
    (none,.ld .weak (.sp .param) 8 [8] (.imm 262144)),
    (none,.alu (.add 64) 9 [.reg 3,.imm 1792]),
    (none,.alu (.add 64) 10 [.reg 3,.imm 1792]),
    (none,.alu (.add 64) 11 [.reg 3,.imm 1792]),
    (none,.alu (.add 64) 12 [.reg 3,.imm 1792]),
    (none,.alu (.add 64) 13 [.reg 3,.imm 3584]),
    (none,.alu (.add 64) 14 [.reg 3,.imm 3712]),
    (none,.alu (.add 64) 15 [.reg 3,.imm 5504]),
    (none,.alu (.add 64) 16 [.reg 3,.imm 7296]),
    (none,.alu (.add 64) 17 [.reg 3,.imm 9088]),
    (none,.alu (.add 64) 18 [.reg 3,.imm 10880]),
    (none,.alu (.mov) 19 [.reg 8]),
    (none,.alu (.mov) 20 [.reg 7]),
    (none,.alu (.mov) 21 [.reg 6]),
    (none,.alu (.mov) 22 [.reg 0]),
    (none,.alu (.mov) 23 [.reg 1]),
    (none,.alu (.mov) 24 [.reg 2]),
    (none,.alu (.madLo 32) 25 [.reg 23,.reg 22,.reg 24]),
    (none,.alu (.setp .ge 32 true) 26 [.reg 25,.reg 4])]
  | ⟨.enc,false⟩ => [
    (none,.alu (.mov) 3 [.imm 786432]),
    (none,.ld .weak (.sp .param) 4 [4,5] (.imm 262176)),
    (none,.ld .weak (.sp .param) 1 [6,7,8,9] (.imm 262184)),
    (none,.ld .weak (.sp .param) 4 [10] (.imm 524288)),
    (none,.ld .weak (.sp .param) 8 [11] (.imm 262168)),
    (none,.ld .weak (.sp .param) 8 [12] (.imm 262160)),
    (none,.ld .weak (.sp .param) 8 [13] (.imm 262152)),
    (none,.ld .weak (.sp .param) 8 [14] (.imm 262144)),
    (none,.alu (.add 64) 15 [.reg 3,.imm 1024]),
    (none,.alu (.mov) 16 [.reg 14]),
    (none,.alu (.mov) 17 [.reg 13]),
    (none,.alu (.mov) 18 [.reg 12]),
    (none,.alu (.mov) 19 [.reg 11]),
    (none,.alu (.mov) 20 [.reg 0]),
    (none,.alu (.mov) 21 [.reg 1]),
    (none,.alu (.mov) 22 [.reg 2]),
    (none,.alu (.madLo 32) 23 [.reg 21,.reg 20,.reg 22]),
    (none,.alu (.setp .ge 32 true) 24 [.reg 23,.reg 10])]
  | ⟨.enc,true⟩ => [
    (none,.alu (.mov) 3 [.imm 786432]),
    (none,.ld .weak (.sp .param) 4 [4,5] (.imm 262176)),
    (none,.ld .weak (.sp .param) 1 [6,7,8,9] (.imm 262184)),
    (none,.ld .weak (.sp .param) 4 [10] (.imm 524288)),
    (none,.ld .weak (.sp .param) 8 [11] (.imm 262168)),
    (none,.ld .weak (.sp .param) 8 [12] (.imm 262160)),
    (none,.ld .weak (.sp .param) 8 [13] (.imm 262152)),
    (none,.ld .weak (.sp .param) 8 [14] (.imm 262144)),
    (none,.alu (.add 64) 15 [.reg 3,.imm 1792]),
    (none,.alu (.mov) 16 [.reg 14]),
    (none,.alu (.mov) 17 [.reg 13]),
    (none,.alu (.mov) 18 [.reg 12]),
    (none,.alu (.mov) 19 [.reg 11]),
    (none,.alu (.mov) 20 [.reg 0]),
    (none,.alu (.mov) 21 [.reg 1]),
    (none,.alu (.mov) 22 [.reg 2]),
    (none,.alu (.madLo 32) 23 [.reg 21,.reg 20,.reg 22]),
    (none,.alu (.setp .ge 32 true) 24 [.reg 23,.reg 10])]
  | ⟨.key,false⟩ => [
    (none,.alu (.mov) 3 [.imm 786432]),
    (none,.alu (.sub 64) 4 [.reg 3,.imm 0]),
    (none,.alu (.setp .lt 64 false) 5 [.reg 4,.imm 16777216]),
    (none,.alu (.selp) 6 [.reg 4,.imm 2147483648,.reg 5]),
    (none,.alu (.add 64) 7 [.reg 6,.imm 17592186044416]),
    (none,.ld .weak (.sp .param) 4 [8] (.imm 524288)),
    (none,.ld .weak (.sp .param) 8 [9] (.imm 262160)),
    (none,.ld .weak (.sp .param) 8 [10] (.imm 262152)),
    (none,.ld .weak (.sp .param) 8 [11] (.imm 262144)),
    (none,.alu (.add 64) 12 [.reg 3,.imm 1024]),
    (none,.alu (.add 64) 13 [.reg 7,.imm 3200]),
    (none,.alu (.add 64) 14 [.reg 3,.imm 3200]),
    (none,.alu (.mov) 15 [.reg 11]),
    (none,.alu (.mov) 16 [.reg 10]),
    (none,.alu (.mov) 17 [.reg 9]),
    (none,.alu (.mov) 18 [.reg 0]),
    (none,.alu (.mov) 19 [.reg 1]),
    (none,.alu (.mov) 20 [.reg 2]),
    (none,.alu (.madLo 32) 21 [.reg 19,.reg 18,.reg 20]),
    (none,.alu (.setp .ge 32 true) 22 [.reg 21,.reg 8])]
  | ⟨.key,true⟩ => [
    (none,.alu (.mov) 3 [.imm 786432]),
    (none,.alu (.sub 64) 4 [.reg 3,.imm 0]),
    (none,.alu (.setp .lt 64 false) 5 [.reg 4,.imm 16777216]),
    (none,.alu (.selp) 6 [.reg 4,.imm 2147483648,.reg 5]),
    (none,.alu (.add 64) 7 [.reg 6,.imm 17592186044416]),
    (none,.ld .weak (.sp .param) 4 [8] (.imm 524288)),
    (none,.ld .weak (.sp .param) 8 [9] (.imm 262160)),
    (none,.ld .weak (.sp .param) 8 [10] (.imm 262152)),
    (none,.ld .weak (.sp .param) 8 [11] (.imm 262144)),
    (none,.alu (.add 64) 12 [.reg 3,.imm 1792]),
    (none,.alu (.add 64) 13 [.reg 7,.imm 5504]),
    (none,.alu (.add 64) 14 [.reg 3,.imm 5504]),
    (none,.alu (.mov) 15 [.reg 11]),
    (none,.alu (.mov) 16 [.reg 10]),
    (none,.alu (.mov) 17 [.reg 9]),
    (none,.alu (.mov) 18 [.reg 0]),
    (none,.alu (.mov) 19 [.reg 1]),
    (none,.alu (.mulLo 32) 20 [.reg 19,.reg 18]),
    (none,.alu (.mov) 21 [.reg 2]),
    (none,.alu (.add 32) 22 [.reg 20,.reg 21]),
    (none,.alu (.setp .ge 32 true) 23 [.reg 22,.reg 8])]

def Mode.flag : Mode → Nat
  | ⟨.setup,false⟩ => 24
  | ⟨.setup,true⟩ => 23
  | ⟨.companion,false⟩ => 26
  | ⟨.companion,true⟩ => 26
  | ⟨.enc,false⟩ => 24
  | ⟨.enc,true⟩ => 24
  | ⟨.key,false⟩ => 22
  | ⟨.key,true⟩ => 23

def Mode.head (a : Mode) (stop : Nat) : Code :=
  a.prologue ++ [(some (a.flag,true),.bra stop)]

def stamp (r : RF) (d : Nat) : List Nat → RF
  | [] => r
  | x :: xs => stamp (put r d x) (d+1) xs

def Mode.after (a : Mode) (p : Args) (i : Nat) (r : RF) : RF :=
  stamp r 0 (match a with
    | ⟨.setup,false⟩ => [32,i/32,i%32,786432,786432,1,786432,17592186830848,(Mode.n ⟨.setup,false⟩),
      p.fourth,p.third,p.pk,p.cfg,787456,789504,790528,p.cfg,p.pk,p.third,p.fourth,
      32,i/32,i%32,i,(decide ((Mode.n ⟨.setup,false⟩) ≤ i)).toNat]
    | ⟨.setup,true⟩ => [32,i/32,i%32,786432,786432,1,786432,17592186830848,(Mode.n ⟨.setup,true⟩),
      p.fourth,p.third,p.pk,p.cfg,788224,791808,793600,p.cfg,p.pk,p.fourth,
      32,i/32,i%32,i,(decide ((Mode.n ⟨.setup,true⟩) ≤ i)).toNat]
    | ⟨.companion,false⟩ => [32,i/32,i%32,786432,(Mode.n ⟨.companion,false⟩),p.fourth,p.third,p.pk,
      p.cfg,787456,787456,787456,787456,788480,788608,789632,790656,791680,
      792704,p.cfg,p.pk,p.third,32,i/32,i%32,i,(decide ((Mode.n ⟨.companion,
      false⟩) ≤ i)).toNat]
    | ⟨.companion,true⟩ => [32,i/32,i%32,786432,(Mode.n ⟨.companion,true⟩),p.fourth,p.third,p.pk,
      p.cfg,788224,788224,788224,788224,790016,790144,791936,793728,795520,
      797312,p.cfg,p.pk,p.third,32,i/32,i%32,i,(decide ((Mode.n ⟨.companion,
      true⟩) ≤ i)).toNat]
    | ⟨.enc,false⟩ => [32,i/32,i%32,786432,p.x.toNat,p.y.toNat,p.msg.toNat,0,0,0,(Mode.n ⟨.enc,
      false⟩),p.fourth,p.third,p.pk,p.cfg,787456,p.cfg,p.pk,p.third,p.fourth,
      32,i/32,i%32,i,(decide ((Mode.n ⟨.enc,false⟩) ≤ i)).toNat]
    | ⟨.enc,true⟩ => [32,i/32,i%32,786432,p.x.toNat,p.y.toNat,p.msg.toNat,0,0,0,(Mode.n ⟨.enc,
      true⟩),p.fourth,p.third,p.pk,p.cfg,788224,p.cfg,p.pk,p.third,p.fourth,
      32,i/32,i%32,i,(decide ((Mode.n ⟨.enc,true⟩) ≤ i)).toNat]
    | ⟨.key,false⟩ => [32,i/32,i%32,786432,786432,1,786432,17592186830848,(Mode.n ⟨.key,false⟩),
      p.third,p.pk,p.cfg,787456,17592186834048,789632,p.cfg,p.pk,p.third,32,
      i/32,i%32,i,(decide ((Mode.n ⟨.key,false⟩) ≤ i)).toNat]
    | ⟨.key,true⟩ => [32,i/32,i%32,786432,786432,1,786432,17592186830848,(Mode.n ⟨.key,true⟩),
      p.third,p.pk,p.cfg,788224,17592186836352,791936,p.cfg,p.pk,p.third,32,
      i/32,i/32*32,i%32,i,(decide ((Mode.n ⟨.key,true⟩) ≤ i)).toNat])

theorem Mode.after_flag (a : Mode) (p : Args) (i : Nat) (r : RF) :
    a.after p i r a.flag = some (decide (a.n ≤ i)).toNat := by
  rcases a with ⟨t,b⟩; cases t <;> cases b <;> rfl

theorem Mode.after_index (a : Mode) (p : Args) (i : Nat) (r : RF) :
    a.after p i r (a.flag-1) = some i := by
  rcases a with ⟨t,b⟩; cases t <;> cases b <;> rfl

theorem Mode.budget (a : Mode) : a.prologue.length + 2 ≤ 26 := by
  rcases a with ⟨t,b⟩; cases t <;> cases b <;> decide

def seeded (r : RF) (i : Nat) := put (put (put r 0 32) 1 (i/32)) 2 (i%32)
theorem compareIndex {i n : Nat} (hi : i < 2^31) (hn : n+31 < 2^31) :
    AluOp.apply (.setp .ge 32 true) [i,n] = (decide (n ≤ i)).toNat := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt,Bool.toNat]
  split_ifs <;> omega
end ExpLUT.InitPTX

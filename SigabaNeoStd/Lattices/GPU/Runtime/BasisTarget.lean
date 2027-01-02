import SigabaNeoStd.Lattices.GPU.Runtime.BasisConvert

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8500000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

namespace Input
variable (v : Input) (L : PtxHeapLayout 1 1) (i k : ℕ)
def signBit := decide (v.mode ≠ 0) && v.signedResult i
def outRegs : Bindings :=
  [(604,k),(605,low (v.row i) v.limbs),(606,IntOp.bit (v.signBit i))] ++ v.frame L i
def turn :=
  if k < v.limbs then point 740 (v.outRegs L i k) else v.exitRow L i
def targetRegs : Bindings :=
  [(611,v.p k%B),(612,(Wide.mu (v.p k)).1),(613,(Wide.mu (v.p k)).2),
    (610,v.targetPtr L.paramsAddr k)] ++ v.outRegs L i k
def chosen := point 747 (v.targetRegs L i k)
def scaledInput := point 910 (v.targetRegs L i k)
def scale := point 1449 ((743,v.evaluation i k)::v.targetRegs L i k)
def rounding := point 750 (v.targetRegs L i k)
def resultAt := point 1625 ((739,v.result i k)::v.outRegs L i k)
def writing := point 1634 ([(1314,v.dst i k),(739,v.result i k)] ++ v.outRegs L i k)
def written := point 1648 (v.outRegs L i k)
def update (M : Mem) := Word.put M 6 (v.width*v.dst i k) v.width (v.result i k)
end Input

theorem mode64 (h : Valid v) : v.mode < B := h.mode.trans (by decide)

theorem openTargets (h : Valid v) (d : Device v.call P L code) :
    Through P t R W M (v.converted L i) M (v.turn L i 0) := by
  have take := congrArg some ((zero64 h.fields.1).trans (decide_eq_false h.limbs.ne'))
  have sign : both (AluOp.apply (.setp .ne 64 true) [v.mode,0]) (IntOp.bit (v.signedResult i)) =
      IntOp.bit (v.signBit i) := by rw [ne64 (mode64 h) (by decide),both_eq];rfl
  rw [Input.turn,ite_eq_left h.limbs]
  refine through (path:=.block 1 [] (.branch false (.block 4 [] .stop))) (d.code t) ?_
  exact path%[1,take,4,rfl,rfl,rfl,rfl,congrArg some sign,kept% 32]

theorem chooseTarget (d : Device v.call P L code) (hk : k < v.limbs)
    (r : Accesses P.init M R) :
    Through P t R W M (v.turn L i k) M (v.chosen L i k) := by
  have u := Regs.source (d.io t) r
  have p := targetLoad (j:=0) u hk (by decide)
  have lo := targetLoad (j:=4) u hk (by decide)
  have top := targetLoad (j:=5) u hk (by decide)
  rw [Input.turn,ite_eq_left hk]
  refine through (path:=
    .block 7 [.load (v.p k%B),.load ((Wide.mu (v.p k)).1),.load ((Wide.mu (v.p k)).2)]
    .stop) (d.code t) ?_
  exact path%[4,p,lo,top,rfl,rfl,kept% 39]

theorem modeTest (h : Valid v) :
    IntOp.taken (AluOp.apply (.setp .eq 64 true) [v.mode,3]) = decide (v.mode=3) := by
  rw [eq64 (mode64 h) (by decide),taken_bit]

theorem chooseScale (h : Valid v) (d : Device v.call P L code) (no : v.mode ≠ 3) :
    Through P t R W M (v.chosen L i k) M (v.scaledInput L i k) := by
  have take := congrArg some ((modeTest h).trans (decide_eq_false no))
  refine through (path:=.block 1 [] (.branch false (.branch true .stop))) (d.code t) ?_
  exact path%[1,take,rfl,rfl,rfl,kept% 39]

theorem chooseRound (h : Valid v) (d : Device v.call P L code) (yes : v.mode = 3) :
    Through P t R W M (v.chosen L i k) M (v.rounding L i k) := by
  have take := congrArg some ((modeTest h).trans (decide_eq_true yes))
  refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
  exact path%[1,take,rfl,rfl,kept% 39]

theorem dst_eq (h : Valid v) (hi : i < v.work) (hk : k < v.limbs) :
    plus (low (plus k (low (v.row i) v.limbs)) v.length) (v.posWord i) = v.dst i k := by
  simp only [pos_eq h hi,plus_eq,low_eq,Nat.mod_add_mod,Nat.mod_mul_mod,Nat.add_mod_mod]
  rw [add_comm k]
  exact Nat.mod_eq_of_lt ((h.dst hi hk).trans (h.bound.trans (by decide)))

theorem addressOut (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) :
    Through P t R W M (v.resultAt L i k) M (v.writing L i k) := by
  have idx := congrArg some (dst_eq h hi hk)
  refine through (path:=.block 9 [] .stop) (d.code t) ?_
  exact path%[9,rfl,rfl,idx,kept% 36]

theorem store (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) (r : Accesses P.init M R) :
    Through P t R (v.own i) M (v.writing L i k) (v.update i k M) (v.written L i k) := by
  have u := Regs.source (d.io t) r
  let after := v.update i k M
  have save (b : ℕ) (w : v.width = 2^b) (small : b = 2 ∨ b = 3) :=
    storeAt (d.io t) (h.dst hi hk) w small (ownOut h hi hk) (sp:=.sp .global)
      (.inr rfl) M (v.result i k)
  rcases h.width with w|w
  · have take := congrArg some ((isFour h.fields.2.2.2.2).trans (decide_eq_true w))
    have put := save 2 w (.inl rfl)
    refine through (path:=.block 1 [] (.branch true (.block 5 [.load (L.outAddrs 0),.store after]
      (.branch true .stop)))) (d.code t) ?_
    exact path%[1,take,u.output,3,put,rfl,rfl,rfl,kept% 35]
  · have take := congrArg some ((isFour h.fields.2.2.2.2).trans (decide_eq_false (by omega)))
    have put := save 3 w (.inr rfl)
    refine through (path:=.block 1 [] (.branch false (.branch true
      (.block 5 [.load (L.outAddrs 0),.store after] .stop)))) (d.code t) ?_
    exact path%[1,take,rfl,u.output,3,put,rfl,rfl,kept% 35]

theorem nextTarget (h : Valid v) (d : Device v.call P L code) (hk : k < v.limbs) :
    Through P t R W M (v.written L i k) M (v.turn L i (k+1)) := by
  have test := Mixed.next h.fields.1 hk
  rw [Input.turn];split
  · rename_i more
    have take := congrArg some (test.trans (decide_eq_true more))
    have next := congrArg some (inc (more.trans h.fields.1))
    refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,next,kept% 34]
  · rename_i last
    have take := congrArg some (test.trans (decide_eq_false last))
    refine through (path:=.block 2 [] (.branch false .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,kept% 26]


end SigabaNeo.Lattices.GPU.Runtime.Basis

import SigabaNeoStd.Lattices.GPU.Runtime.BasisPosition

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8800000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

namespace Input
variable (v : Input) (L : PtxHeapLayout 1 1) (i k : ℕ)
def digitRegs : Bindings :=
  let c := (v.negative i k).toNat
  if v.s.width = 4 then [(92,k),(88,c),(91,0),(87,L.inAddrs 0)] ++ v.frame L i
  else [(347,k),(88,c),(346,0),(345,plus v.s.limbs (v.first i)),(87,L.inAddrs 0)] ++ v.frame L i
def signedAt := point 733 ((88,(v.negative i (v.size i)).toNat)::v.frame L i)
def current :=
  if k < v.size i then point (if v.s.width = 4 then 95 else 414) (v.digitRegs L i k)
  else v.signedAt L i
def colRegs : Bindings :=
  let f := (v.atSource i k).factor%B
  let a := v.raw i k
  let mu := Wide.mu (v.q i k)
  let loc := Mixed.slot L.paramsAddr (v.origin i) k
  if v.s.width = 4 then
    [(111,low f a),(110,DoubleWord.high f a),(112,mu.2),(113,mu.1),(114,v.q i k%B),
      (96,loc)] ++ v.digitRegs L i k
  else
    [(366,low f a),(365,DoubleWord.high f a),(367,mu.2),(368,mu.1),(369,v.q i k%B),
      (351,loc)] ++ v.digitRegs L i k
def collected :=
  point (if v.s.width = 4 then 117 else 436) (v.colRegs L i k)
end Input

theorem startWeighted (d : Device v.call P L code) (yes : v.weighted = true) :
    Through P t R W M (v.positioned L i) M (v.converted L i) := by
  have take := congrArg some ((taken_bit v.weighted).trans yes)
  have sign : 0 = IntOp.bit (v.signedResult i) := by rw [Input.signedResult,yes];rfl
  refine through (path:=.branch true .stop) (d.code t) ?_
  exact path%[take,rfl,rfl,congrArg some sign,kept% 32]

theorem startExact (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (no : v.weighted = false) (r : Accesses P.init M R) :
    Through P t R W M (v.positioned L i) M (v.current L i 0) := by
  have u := Regs.source (d.io t) r
  have skip := congrArg some ((taken_bit v.weighted).trans no)
  have size := congrArg some ((zero64 (h.size64 hi)).trans (decide_eq_false (h.size hi).1.ne'))
  have init : 0 = (v.negative i 0).toNat := rfl
  have w := isFour h.shape.width_lt
  rw [Input.current,ite_eq_left (h.size hi).1,Input.digitRegs]
  by_cases hw : v.s.width = 4
  · simp only [hw,ite_true]
    have take := congrArg some (w.trans (decide_eq_true hw))
    refine through (path:=.branch false (.block 3 [.load (L.inAddrs 0)] (.branch false
      (.block 1 [] (.branch true (.block 3 [] .stop)))))) (d.code t) ?_
    exact path%[skip,u.input 0,2,size,1,take,3,rfl,rfl,rfl,congrArg some init,kept% 34]
  · simp only [hw,ite_false]
    have take := congrArg some (w.trans (decide_eq_false hw))
    refine through (path:=.branch false (.block 3 [.load (L.inAddrs 0)] (.branch false
      (.block 1 [] (.branch false (.branch true (.block 4 [] .stop))))))) (d.code t) ?_
    exact path%[skip,u.input 0,2,size,1,take,rfl,4,rfl,rfl,rfl,congrArg some init,kept% 35]

theorem finishSign (d : Device v.call P L code) (no : v.weighted = false) :
    Through P t R W M (v.signedAt L i) M (v.converted L i) := by
  have sign := nzFlag (v.negative i (v.size i))
  have e : v.signedResult i = v.negative i (v.size i) := by simp [Input.signedResult,no]
  rw [Input.converted,e]
  refine through (path:=.block 1 [] .stop) (d.code t) ?_
  exact path%[1,rfl,rfl,congrArg some sign,kept% 32]


end SigabaNeo.Lattices.GPU.Runtime.Basis

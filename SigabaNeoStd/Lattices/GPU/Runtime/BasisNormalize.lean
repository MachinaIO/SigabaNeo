import SigabaNeoStd.Lattices.GPU.Runtime.BasisTarget

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

/-! Independent centering of each scaled summand. The branch is strict
at one half. It can therefore differ from the final carry obtained when
centering a joint representative. -/
namespace Input
variable (v : Input) (L : PtxHeapLayout 1 1) (i k j : ℕ)
def weightRegs : Bindings :=
  [(743,v.sum i k j),(745,L.inAddrs 0),(746,plus v.weightOrigin k),
    (if v.s.width = 4 then 747 else 1001,j+v.first i)] ++ v.targetRegs L i k
def weightHead :=
  if j < v.size i then point (if v.s.width = 4 then 924 else 1243) (v.weightRegs L i k j)
  else v.scale L i k
def normalized :=
  if v.s.width = 4 then point 1018 ([(825,v.scaledAt i j),(808,v.q i j%B)] ++ v.weightRegs L i k j)
  else point 1337 ([(1079,v.scaledAt i j),(1062,v.q i j%B)] ++ v.weightRegs L i k j)
def centeredAt :=
  let z := v.magnitude i j
  let sign := IntOp.bit (v.negated i j)
  let addr := v.weightPtr L.paramsAddr i k j
  if v.s.width = 4 then point 1038 ([(845,z),(838,sign),(844,addr)] ++ v.weightRegs L i k j)
  else point 1357 ([(1099,z),(1092,sign),(1098,addr)] ++ v.weightRegs L i k j)
def termAt :=
  let x := v.term i k j
  let sign := IntOp.bit (v.negated i j)
  if v.s.width = 4 then point 1113 ([(904,x),(838,sign)] ++ v.weightRegs L i k j)
  else point 1432 ([(1158,x),(1092,sign)] ++ v.weightRegs L i k j)
end Input

theorem endWord (h : Valid v) (hi : i < v.work) :
    plus (v.size i) (v.first i) = v.size i+v.first i := by
  rw [plus_eq,Nat.mod_eq_of_lt ((h.size hi).2.1.trans_lt h.srcLimit)]

theorem startSum (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (yes : v.weighted = true) (r : Accesses P.init M R) :
    Through P t R W M (v.scaledInput L i k) M (v.weightHead L i k 0) := by
  have flag := congrArg some ((congrArg IntOp.taken (nzFlag v.weighted)).trans
    ((taken_bit _).trans yes))
  have endAt : IntOp.taken (geU 64 (v.first i) (plus (v.size i) (v.first i))) = false := by
    rw [endWord h hi,geU_eq ((h.first hi).trans h.srcLimit)
      ((h.size hi).2.1.trans_lt h.srcLimit),taken_bit,decide_eq_false]
    have := (h.size hi).1;omega
  have skip := congrArg some endAt
  have u := Regs.source (d.io t) r
  have cmp := isFour h.shape.width_lt
  rw [Input.weightHead,ite_eq_left (h.size hi).1,Input.weightRegs,zero_add]
  by_cases hw : v.s.width = 4
  · have take := congrArg some (cmp.trans (decide_eq_true hw))
    simp only [hw,ite_true]
    refine through (path:=.block 1 [] (.branch true (.block 3 [] (.branch false
      (.block 4 [.load (L.inAddrs 0)] (.branch true (.block 1 [] .stop))))))) (d.code t) ?_
    exact path%[1,flag,3,skip,1,u.input 0,2,take,1,rfl,rfl,kept% 43]
  · have take := congrArg some (cmp.trans (decide_eq_false hw))
    simp only [hw,ite_false]
    refine through (path:=.block 1 [] (.branch true (.block 3 [] (.branch false
      (.block 4 [.load (L.inAddrs 0)] (.branch false (.branch true (.block 1 []
      .stop)))))))) (d.code t) ?_
    exact path%[1,flag,3,skip,1,u.input 0,2,take,rfl,1,rfl,rfl,kept% 43]

theorem normalize (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hj : j < v.size i) (r : Accesses P.init M R) :
    Through P t R W M (v.weightHead L i k j) M (v.normalized L i k j) := by
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have idx0 := Mixed.lookup (b:=0) (i:=j+v.first i) (j:=0) (head:=v.header) (tail:=v.tail)
    (m:=v.sources) (src:=v.src) u (s:=v.s) rfl (origin_base v) (h.src hi hj) (by decide)
    ((h.atIndex hi hj).trans h.shape.small.2.2.2.1)
  have factor0 := Mixed.lookup (b:=0) (i:=j+v.first i) (j:=1) (head:=v.header) (tail:=v.tail)
    (m:=v.sources) (src:=v.src) u (s:=v.s) rfl (origin_base v) (h.src hi hj) (by decide)
    (show (v.atSource i j).factor%B < B from Nat.mod_lt _ (by decide))
  have pointer : plus v.sourceOrigin (low (j+v.first i) 3) =
      plus (low (j+v.first i) 3) v.sourceOrigin := by rw [plus_eq,plus_eq,add_comm]
  have idx := move idx0 (congrArg (fun w => offset (plus L.paramsAddr (scaled w 3)) 0) pointer)
  have factor := move factor0 (congrArg (fun w => offset (plus L.paramsAddr (scaled w 3)) 8) pointer)
  have modulus := u.field args (h.atIndex hi hj) rfl
  have mu := u.pair args (h.atIndex hi hj) rfl
  have val := congrArg some (Wide.product_eq (Nat.mod_lt (v.atSource i j).factor (by decide))
    (h.shape.at_lt v.x ((v.atSource i j).index*v.s.degree+v.baseAt i)) (h.q hi hj).1 (h.q hi hj).2)
  rw [Input.weightHead,ite_eq_left hj,Input.normalized,Input.weightRegs]
  by_cases hw : v.s.width = 4
  · simp only [hw,ite_true]
    have data := dataLoad (k:=2) h u i (h.atIndex hi hj) hw (by decide)
    refine through (path:=
      .block 94 [.load ((v.atSource i j).index),.load (v.raw i j),.load ((v.atSource i j).factor%B),.load ((Wide.mu (v.q i j)).2),.load ((Wide.mu (v.q i j)).1),.load (v.q i j%B)]
      .stop) (d.code t) ?_
    exact path%[4,idx,10,data,factor,2,mu.2,2,mu.1,49,modulus,21,rfl,rfl,val,kept% 44]
  · simp only [hw,ite_false]
    have data := dataLoad (k:=3) h u i (h.atIndex hi hj) (h.shape.width.resolve_left hw) (by decide)
    refine through (path:=
      .block 94 [.load ((v.atSource i j).index),.load (v.raw i j),.load ((v.atSource i j).factor%B),.load ((Wide.mu (v.q i j)).2),.load ((Wide.mu (v.q i j)).1),.load (v.q i j%B)]
      .stop) (d.code t) ?_
    exact path%[4,idx,10,data,factor,2,mu.2,2,mu.1,49,modulus,21,rfl,rfl,val,kept% 44]


end SigabaNeo.Lattices.GPU.Runtime.Basis

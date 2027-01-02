import SigabaNeoStd.Lattices.GPU.Runtime.BasisStart
import SigabaNeoStd.Lattices.GPU.Runtime.BasisScratch

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 9500000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

namespace Input
variable (v : Input) (L : PtxHeapLayout 1 1) (i k : ℕ)
def evaluated (x : ℕ) :=
  if v.s.width = 4 then point 227 ((116,x)::v.colRegs L i k)
  else point 551 ((371,x)::v.colRegs L i k)
def inner (j x : ℕ) :=
  if j = 0 then v.evaluated L i k x
  else if v.s.width = 4 then point 122 ([(117,j),(116,x)] ++ v.colRegs L i k)
  else point 449 ([(380,j),(371,x),(376,v.slotAt L i (j-1)),
    (379,Mixed.slot L.paramsAddr (v.origin i) (j-1))] ++ v.colRegs L i k)
def iterated (j x : ℕ) :=
  if v.s.width = 4 then point 225 ([(117,j),(116,x)] ++ v.colRegs L i k)
  else point 546 ([(380,j+1),(371,x),(376,v.slotAt L i j),
    (379,Mixed.slot L.paramsAddr (v.origin i) j),(382,neg64 (scaled v.length 3))] ++ v.colRegs L i k)
end Input

theorem loadColumn (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.size i) (r : Accesses P.init M R) :
    Through P t R W M (v.current L i k) M (v.collected L i k) := by
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have idx := sourceLoad (l:=0) h u hi hk (by decide)
  have factor := sourceLoad (l:=1) h u hi hk (by decide)
  have modulus := u.field args (h.atIndex hi hk) rfl
  have mu := u.pair args (h.atIndex hi hk) rfl
  rw [Input.current,ite_eq_left hk,Input.collected,Input.colRegs,Input.digitRegs]
  by_cases hw : v.s.width = 4
  · simp only [hw,ite_true]
    have data := dataLoad (k:=2) h u i (h.atIndex hi hk) hw (by decide)
    refine through (path:=
      .block 22 [.load ((v.atSource i k).index),.load (v.raw i k),.load ((v.atSource i k).factor%B),.load ((Wide.mu (v.q i k)).2),.load ((Wide.mu (v.q i k)).1),.load (v.q i k%B)]
      .stop) (d.code t) ?_
    exact path%[4,idx,10,data,factor,2,mu.2,mu.1,modulus,rfl,rfl,kept% 42]
  · simp only [hw,ite_false]
    have data := dataLoad (k:=3) h u i (h.atIndex hi hk) (h.shape.width.resolve_left hw) (by decide)
    refine through (path:=
      .block 22 [.load ((v.atSource i k).index),.load (v.raw i k),.load ((v.atSource i k).factor%B),.load ((Wide.mu (v.q i k)).2),.load ((Wide.mu (v.q i k)).1),.load (v.q i k%B)]
      .stop) (d.code t) ?_
    exact path%[4,idx,10,data,factor,2,mu.2,mu.1,modulus,rfl,rfl,kept% 43]

theorem startEval (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.size i) :
    Through P t R W M (v.collected L i k) M (v.inner L i k k 0) := by
  have fit := hk.trans (h.size64 hi)
  have test := zero64 fit
  rw [Input.collected,Input.inner,Input.colRegs,Input.digitRegs]
  cases k with
  | zero =>
    rw [ite_eq_left rfl,Input.evaluated,Input.colRegs,Input.digitRegs]
    have take := congrArg some (test.trans (decide_eq_true rfl))
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 43]
    · simp only [hw,ite_false]
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 44]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    have take := congrArg some (test.trans (decide_eq_false (Nat.succ_ne_zero _)))
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.block 2 [] (.branch false (.block 2 [] .stop))) (d.code t) ?_
      exact path%[2,take,2,rfl,rfl,kept% 44]
    · simp only [hw,ite_false]
      have prod : low v.length (plus (j+1) (B-1)) = low j v.length := by
        rw [dec fit,low_eq,low_eq,mul_comm]
      have buf := congrArg (fun z => some (plus (v.workPtr L i) (scaled z 3))) prod
      have loc := congrArg some (colStart v L.paramsAddr i j)
      refine through (path:=.block 2 [] (.branch false (.block 10 [] .stop))) (d.code t) ?_
      exact path%[2,take,10,rfl,rfl,rfl,rfl,buf,loc,kept% 43]


end SigabaNeo.Lattices.GPU.Runtime.Basis

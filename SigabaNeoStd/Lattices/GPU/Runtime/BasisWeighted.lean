import SigabaNeoStd.Lattices.GPU.Runtime.BasisCenter
import SigabaNeoStd.Lattices.GPU.Runtime.BasisScale

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7400000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

def Input.summed (v : Input) (L : PtxHeapLayout 1 1) (i k j : ℕ) :=
  point (if v.s.width = 4 then 1126 else 1445)
    ([(743,v.sum i k (j+1)),(745,L.inAddrs 0),(746,plus v.weightOrigin k),
      (if v.s.width = 4 then 747 else 1001,j+v.first i)] ++ v.targetRegs L i k)

theorem addTerm (h : Valid v) (d : Device v.call P L code) (hk : k < v.limbs) :
    Through P t R W M (v.termAt L i k j) M (v.summed L i k j) := by
  have term : v.term i k j < v.p k := Nat.mod_lt _ (h.p hk).1
  have total := sum_lt h i hk j
  rw [Input.termAt,Input.summed,Input.weightRegs]
  cases sign : v.negated i j with
  | false =>
    have val : sumWord (v.term i k j) (v.sum i k j) (v.p k%B) = v.sum i k (j+1) := by
      rw [Reduction.sum_eq term total (h.p hk).2,Input.sum,sign];rfl
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.branch false (.branch true (.block 6 [] .stop))) (d.code t) ?_
      exact path%[rfl,rfl,6,rfl,rfl,congrArg some val,kept% 42]
    · simp only [hw,ite_false]
      refine through (path:=.branch false (.branch true (.block 6 [] .stop))) (d.code t) ?_
      exact path%[rfl,rfl,6,rfl,rfl,congrArg some val,kept% 42]
  | true =>
    have val : Mixed.revSub (v.sum i k j) (v.term i k j) (v.p k%B) = v.sum i k (j+1) := by
      rw [Mixed.revSub_eq total term (h.p hk).2,Input.sum,sign];rfl
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.branch true (.block 4 [] (.branch true .stop))) (d.code t) ?_
      exact path%[rfl,4,rfl,rfl,rfl,congrArg some val,kept% 42]
    · simp only [hw,ite_false]
      refine through (path:=.branch true (.block 4 [] (.branch true .stop))) (d.code t) ?_
      exact path%[rfl,4,rfl,rfl,rfl,congrArg some val,kept% 42]

theorem sumNext (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hj : j < v.size i) (yes : v.weighted = true) :
    Through P t R W M (v.summed L i k j) M (v.weightHead L i k (j+1)) := by
  have lim := (h.size hi).2.1.trans_lt h.srcLimit
  have fit : j+1+v.first i < B := by omega
  have step : plus (j+v.first i) 1 = j+1+v.first i := by
    rw [inc (by omega)];omega
  have test : IntOp.taken (ltU 64 (plus (j+v.first i) 1) (plus (v.size i) (v.first i))) =
      decide (j+1 < v.size i) := by
    rw [step,endWord h hi,lt_branch fit lim]
    exact decide_eq_decide.mpr (by omega)
  rw [Input.summed,Input.weightHead]
  by_cases more : j+1 < v.size i
  · have take := congrArg some (test.trans (decide_eq_true more))
    rw [ite_eq_left more,Input.weightRegs]
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.block 3 [] (.branch true .stop)) (d.code t) ?_
      exact path%[3,take,rfl,rfl,rfl,rfl,rfl,congrArg some step,kept% 39]
    · simp only [hw,ite_false]
      refine through (path:=.block 3 [] (.branch true .stop)) (d.code t) ?_
      exact path%[3,take,rfl,rfl,rfl,rfl,rfl,congrArg some step,kept% 39]
  · have take := congrArg some (test.trans (decide_eq_false more))
    have e : j+1 = v.size i := by omega
    rw [ite_eq_right more,Input.scale,Input.evaluation,ite_eq_left yes,e]
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.block 3 [] (.branch false (.branch true .stop))) (d.code t) ?_
      exact path%[3,take,rfl,rfl,rfl,kept% 40]
    · simp only [hw,ite_false]
      refine through (path:=.block 3 [] (.branch false .stop)) (d.code t) ?_
      exact path%[3,take,rfl,rfl,kept% 40]

theorem weightedScale (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) (yes : v.weighted = true) (r : Accesses P.init M R) :
    Through P t R W M (v.scaledInput L i k) M (v.scale L i k) := by
  have path := Mixed.each (P:=P) (t:=t) (R:=R) (W:=W) (M:=M) (n:=v.size i)
    (v.weightHead L i k) (fun j hj =>
      (normalize h d hi hj r).chain ((centerTerm h d hi hj).chain
        ((multiplyWeight h d hi hj hk yes r).chain ((addTerm h d hk).chain (sumNext h d hi hj yes)))))
  have last : v.weightHead L i k (v.size i) = v.scale L i k := by simp [Input.weightHead]
  rw [last] at path
  exact (startSum h d hi yes r).chain path


end SigabaNeo.Lattices.GPU.Runtime.Basis

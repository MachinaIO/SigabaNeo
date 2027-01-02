import SigabaNeoStd.Lattices.GPU.Runtime.BasisTarget

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 12800000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

/-! Scaling and corrected removal of source towers. A retained coefficient
is normalized with the target modulus before subtracting the correction. -/
namespace Input
variable (v : Input) (L : PtxHeapLayout 1 1) (i k : ℕ)
def scaledResult := point 1524 ((739,v.product i k)::v.targetRegs L i k)
def loaded := point 1540 ([(1235,v.retained i k),(739,v.product i k)] ++ v.targetRegs L i k)
def adjustment := (v.retained i k%v.p k+v.p k-v.product i k)%v.p k
def adjusted := point 1550 ((1247,v.adjustment i k)::v.targetRegs L i k)
end Input

theorem sum_lt (h : Valid v) (i : ℕ) (hk : k < v.limbs) (j : ℕ) :
    v.sum i k j < v.p k := by
  cases j with
  | zero => exact (h.p hk).1
  | succ j =>
    rw [Input.sum]
    split <;> exact Nat.mod_lt _ (h.p hk).1

theorem evaluation_lt (h : Valid v) (i : ℕ) (hk : k < v.limbs) : v.evaluation i k < v.p k := by
  rw [Input.evaluation];split
  · exact sum_lt h i hk _
  · exact Nat.mod_lt _ (h.p hk).1

theorem applyScale (h : Valid v) (d : Device v.call P L code) (hk : k < v.limbs)
    (r : Accesses P.init M R) :
    Through P t R W M (v.scale L i k) M (v.scaledResult L i k) := by
  have factor := targetLoad (j:=1) (Regs.source (d.io t) r) hk (by decide)
  have val := congrArg some (Wide.product_eq
    (Nat.mod_lt (v.target k).scale (by decide : 0 < B))
    ((evaluation_lt h i hk).trans_le (h.p hk).2) (h.p hk).1 (h.p hk).2)
  refine through (path:=.block 75 [.load ((v.target k).scale%B)] .stop) (d.code t) ?_
  exact path%[factor,74,rfl,rfl,val,kept% 39]

theorem dropTest (h : Valid v) :
    IntOp.taken (AluOp.apply (.setp .ne 64 true) [v.mode,2]) = decide (v.mode≠2) := by
  rw [ne64 (mode64 h) (by decide),taken_bit]

theorem noDrop (h : Valid v) (d : Device v.call P L code) (no : v.mode ≠ 3)
    (plain : v.mode ≠ 2) :
    Through P t R W M (v.scaledResult L i k) M (v.resultAt L i k) := by
  have take := congrArg some ((dropTest h).trans (decide_eq_true plain))
  rw [Input.resultAt,Input.result,ite_eq_right no,ite_eq_right plain]
  refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
  exact path%[1,take,rfl,rfl,kept% 36]

theorem loadRetained (h : Valid v) (d : Device v.call P L code) (hk : k < v.limbs)
    (drop : v.mode = 2) (r : Accesses P.init M R) :
    Through P t R W M (v.scaledResult L i k) M (v.loaded L i k) := by
  have skip := congrArg some ((dropTest h).trans (decide_eq_false (not_not.mpr drop)))
  have u := Regs.source (d.io t) r
  have idx := targetLoad (j:=2) u hk (by decide)
  have bound := h.retained drop k hk
  have lim := bound.trans h.shape.small.2.2.2.1
  change Load _ _ _ _ _ _ ((v.target k).index%B) at idx
  rw [Nat.mod_eq_of_lt lim] at idx
  have cmp := isFour h.shape.width_lt
  rcases h.shape.width with hw|hw
  · have take := congrArg some (cmp.trans (decide_eq_true hw))
    have data := dataLoad (k:=2) h u i bound hw (by decide)
    refine through (path:=.block 1 [] (.branch false
      (.block 5 [.load (L.inAddrs 0),.load ((v.target k).index)] (.branch true
      (.block 3 [.load (v.retained i k)] (.branch true .stop)))))) (d.code t) ?_
    exact path%[1,skip,1,u.input 0,idx,2,take,2,data,rfl,rfl,rfl,kept% 41]
  · have take := congrArg some (cmp.trans (decide_eq_false (by omega)))
    have data := dataLoad (k:=3) h u i bound hw (by decide)
    refine through (path:=.block 1 [] (.branch false
      (.block 5 [.load (L.inAddrs 0),.load ((v.target k).index)] (.branch false (.branch true
      (.block 3 [.load (v.retained i k)] .stop)))))) (d.code t) ?_
    exact path%[1,skip,1,u.input 0,idx,2,take,rfl,2,data,rfl,rfl,kept% 41]

theorem adjust (h : Valid v) (d : Device v.call P L code) (hk : k < v.limbs) :
    Through P t R W M (v.loaded L i k) M (v.adjusted L i k) := by
  have e : Mixed.revSub (norm (v.retained i k) (v.p k)) (v.product i k) (v.p k%B) =
      v.adjustment i k := by
    have b : v.retained i k < B := h.shape.at_lt _ _
    rw [norm_eq b (h.p hk).1 (h.p hk).2,Mixed.revSub_eq (Nat.mod_lt _ (h.p hk).1)
      (show v.product i k < v.p k from Nat.mod_lt _ (h.p hk).1) (h.p hk).2]
    rfl
  refine through (path:=.block 10 [] .stop) (d.code t) ?_
  exact path%[10,rfl,rfl,congrArg some e,kept% 39]

theorem corrected (h : Valid v) (d : Device v.call P L code) (hk : k < v.limbs)
    (drop : v.mode = 2) (r : Accesses P.init M R) :
    Through P t R W M (v.adjusted L i k) M (v.resultAt L i k) := by
  have factor := targetLoad (j:=3) (Regs.source (d.io t) r) hk (by decide)
  have b : v.adjustment i k < v.p k := Nat.mod_lt _ (h.p hk).1
  have e : Wide.product (v.adjustment i k) ((v.target k).correction%B) (v.p k) = v.result i k := by
    rw [Wide.product_eq (b.trans_le (h.p hk).2) (Nat.mod_lt _ (by decide)) (h.p hk).1 (h.p hk).2,
      mul_comm,Input.result,ite_eq_right (by omega),ite_eq_left drop]
    rfl
  refine through (path:=.block 75 [.load ((v.target k).correction%B)] .stop) (d.code t) ?_
  exact path%[factor,74,rfl,rfl,congrArg some e,kept% 35]

theorem finishScale (h : Valid v) (d : Device v.call P L code) (hk : k < v.limbs)
    (no : v.mode ≠ 3) (r : Accesses P.init M R) :
    Through P t R W M (v.scale L i k) M (v.resultAt L i k) := by
  refine (applyScale h d hk r).chain ?_
  by_cases drop : v.mode = 2
  · exact (loadRetained h d hk drop r).chain ((adjust h d hk).chain (corrected h d hk drop r))
  · exact noDrop h d no drop


end SigabaNeo.Lattices.GPU.Runtime.Basis

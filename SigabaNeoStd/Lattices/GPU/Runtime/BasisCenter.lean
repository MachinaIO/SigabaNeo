import SigabaNeoStd.Lattices.GPU.Runtime.BasisNormalize

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 11200000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

def cmpHalf (q x : ℕ) := asPred (pairTest .gt (Mixed.twice x) (Mixed.radix (q%B)))

theorem negated_eq (h : Valid v) (hi : i < v.work) (hj : j < v.size i) :
    cmpHalf (v.q i j) (v.scaledAt i j) = IntOp.bit (v.negated i j) :=
  Mixed.strict (h.q hi hj).1 (h.q hi hj).2
    (show v.scaledAt i j < B from (Nat.mod_lt _ (h.q hi hj).1).trans_le (h.q hi hj).2)

theorem magnitude_eq (h : Valid v) (hi : i < v.work) (hj : j < v.size i) :
    IntOp.choose (minus (v.q i j%B) (v.scaledAt i j)) (v.scaledAt i j)
      (cmpHalf (v.q i j) (v.scaledAt i j)) = v.magnitude i j := by
  rw [negated_eq h hi hj,choose_eq,Input.magnitude]
  split
  · rename_i neg
    have gt := of_decide_eq_true (p:=v.q i j < 2*v.scaledAt i j) neg
    have b : v.scaledAt i j < v.q i j := Nat.mod_lt _ (h.q hi hj).1
    have := (h.q hi hj).2
    rw [minus_eq _ _ (by unfold base;omega),base]
    omega
  · rfl

theorem magnitude_lt (h : Valid v) (hi : i < v.work) (hj : j < v.size i) :
    v.magnitude i j < B := by
  have b : v.scaledAt i j < v.q i j := Nat.mod_lt _ (h.q hi hj).1
  have := (h.q hi hj).2
  rw [Input.magnitude,Input.negated]
  split <;> simp only [decide_eq_true_eq] at * <;> omega

theorem centerTerm (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hj : j < v.size i) :
    Through P t R W M (v.normalized L i k j) M (v.centeredAt L i k j) := by
  have val := congrArg some (magnitude_eq h hi hj)
  have sign := congrArg some (negated_eq h hi hj)
  rw [Input.normalized,Input.centeredAt,Input.weightRegs]
  by_cases hw : v.s.width = 4
  · simp only [hw,ite_true]
    refine through (path:=.block 20 [] .stop) (d.code t) ?_
    exact path%[20,rfl,rfl,val,sign,kept% 44]
  · simp only [hw,ite_false]
    refine through (path:=.block 20 [] .stop) (d.code t) ?_
    exact path%[20,rfl,rfl,val,sign,kept% 44]

theorem multiplyWeight (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hj : j < v.size i) (hk : k < v.limbs) (yes : v.weighted = true)
    (r : Accesses P.init M R) :
    Through P t R W M (v.centeredAt L i k j) M (v.termAt L i k j) := by
  have wt := weightLoad h (Regs.source (d.io t) r) hi hj hk yes
  have b : v.weight i k j < B := Nat.mod_lt _ (by decide)
  have val := congrArg some (Wide.product_eq (magnitude_lt h hi hj) b (h.p hk).1 (h.p hk).2)
  rw [Input.centeredAt,Input.termAt,Input.weightRegs]
  by_cases hw : v.s.width = 4
  · simp only [hw,ite_true]
    refine through (path:=.block 75 [.load (v.weight i k j)] .stop) (d.code t) ?_
    exact path%[wt,74,rfl,rfl,val,kept% 44]
  · simp only [hw,ite_false]
    refine through (path:=.block 75 [.load (v.weight i k j)] .stop) (d.code t) ?_
    exact path%[wt,74,rfl,rfl,val,kept% 44]


end SigabaNeo.Lattices.GPU.Runtime.Basis

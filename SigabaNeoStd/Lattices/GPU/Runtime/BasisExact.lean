import SigabaNeoStd.Lattices.GPU.Runtime.BasisTarget

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12200000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

/-! Exact evaluation starts at -1 for a negative centered representative.
After the Horner traversal this subtracts the product of source moduli. -/
namespace Input
variable (v : Input) (L : PtxHeapLayout 1 1) (i k j x : ℕ)
def evalHead :=
  if j = 0 then point 1449 ((743,x)::v.targetRegs L i k)
  else point 1136 ([(917,j),(743,x)] ++ v.targetRegs L i k)
def reduced := point 1239 ([(917,j),(743,x)] ++ v.targetRegs L i k)
end Input

theorem seed_eq (h : Valid v) (i : ℕ) (hk : k < v.limbs) (no : v.weighted = false) :
    IntOp.choose (plus (v.p k%B) (B-1)) 0 (IntOp.bit (v.signBit i)) = v.seed i k := by
  have e : v.signBit i = v.centered i := by
    simp [Input.signBit,Input.centered,Input.signedResult,no]
  have b := h.p hk
  have prev : plus (v.p k%B) (B-1) = v.p k-1 := by
    rw [plus_eq,base,Nat.mod_add_mod];omega
  rw [e,choose_eq,prev];rfl

theorem seed_lt (h : Valid v) (i : ℕ) (hk : k < v.limbs) : v.seed i k < v.p k := by
  have := (h.p hk).1
  rw [Input.seed];split <;> omega

theorem startEvaluation (h : Valid v) (d : Device v.call P L code)
    (hi : i < v.work) (hk : k < v.limbs) (no : v.weighted = false) :
    Through P t R W M (v.scaledInput L i k) M (v.evalHead L i k (v.size i) (v.seed i k)) := by
  have flag := congrArg some ((congrArg IntOp.taken (nzFlag v.weighted)).trans
    ((taken_bit _).trans no))
  have take := congrArg some ((zero64 (h.size64 hi)).trans (decide_eq_false (h.size hi).1.ne'))
  have init := congrArg some (seed_eq h i hk no)
  rw [Input.evalHead,ite_eq_right (h.size hi).1.ne']
  refine through (path:=.block 1 [] (.branch false (.branch true (.block 3 [] (.branch false
    (.block 1 [] .stop)))))) (d.code t) ?_
  exact path%[1,flag,rfl,3,take,1,rfl,rfl,rfl,init,kept% 39]

theorem evalResidue (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) (no : v.weighted = false) (ready : Ready v P i M)
    (hj : j < v.size i) (hx : x < v.p k) :
    Through P t (v.access i) W M (v.evalHead L i k (j+1) x) M
      (v.reduced L i k j ((v.q i j*x+v.digit i j)%v.p k)) := by
  have u := Regs.source (d.io t) ready.source
  have args : v.call.params = v.s.params v.args := rfl
  have idx := decIndex h u hi hj
  have modulus := u.field args (h.atIndex hi hj) rfl
  have data := decLoad h d t hi no (ready.saved no) le_rfl hj
  have value := congrArg some (Mixed.horner (h.p hk).1 (h.p hk).2
    (h.q hi hj).1 (h.q hi hj).2 (hx.trans_le (h.p hk).2) (h.digit64 hi hj))
  have step := congrArg some (dec (lt_of_le_of_lt hj (h.size64 hi) : j+1 < B))
  rw [Input.evalHead,ite_eq_right (Nat.succ_ne_zero _)]
  refine through (path:=
    .block 103 [.load ((v.atSource i j).index),.load (v.q i j%B),.load (v.digit i j)]
    .stop) (d.code t) ?_
  exact path%[5,idx,2,modulus,10,data,83,rfl,rfl,step,value,kept% 39]

theorem evalBack (h : Valid v) (d : Device v.call P L code)
    (hi : i < v.work) (hj : j < v.size i) :
    Through P t R W M (v.reduced L i k j x) M (v.evalHead L i k j x) := by
  have test := zero64 (hj.trans (h.size64 hi))
  rw [Input.evalHead];split
  · rename_i e
    have take := congrArg some (test.trans (decide_eq_true e))
    refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
    exact path%[1,take,rfl,rfl,kept% 40]
  · rename_i ne
    have take := congrArg some (test.trans (decide_eq_false ne))
    refine through (path:=.block 1 [] (.branch false (.branch true .stop))) (d.code t) ?_
    exact path%[1,take,rfl,rfl,rfl,kept% 41]

theorem exactScale (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) (no : v.weighted = false) (ready : Ready v P i M) :
    Through P t (v.access i) W M (v.scaledInput L i k) M (v.scale L i k) := by
  have last : v.scale L i k = v.evalHead L i k 0 (v.exactValue i k) := by
    rw [Input.scale,Input.evaluation,ite_eq_right (by simp [no])];rfl
  rw [last]
  refine (startEvaluation h d hi hk no).chain ?_
  exact Mixed.evaluateFrom (v.stream i) (n:=v.size i) (v.evalHead L i k) (h.p hk).1
    (seed_lt h i hk) (fun _ hj _ hx =>
      (evalResidue h d hi hk no ready hj hx).chain (evalBack h d hi hj))


end SigabaNeo.Lattices.GPU.Runtime.Basis

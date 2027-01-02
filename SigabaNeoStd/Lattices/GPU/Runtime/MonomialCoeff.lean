import SigabaNeoStd.Lattices.GPU.Runtime.MonomialModes

namespace SigabaNeo.Lattices.GPU.Runtime.Monomial
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! Read the coefficient shifted by the exponent, reducing modulo 2N.
The upper half of the period contributes with the opposite sign. -/
def sourceWord (v : Input) (i : ℕ) :=
  modWord (plus (minus v.s.period v.k) (v.s.j i)) v.s.period (Wide.mu v.s.period).2

theorem src_eq (h : Valid v) (i : ℕ) : sourceWord v i = v.src i := by
  have k := h.k
  have l := h.shape.degree_lt
  have j := h.shape.j i
  have b : v.s.period-v.k+v.s.j i < B := by unfold Shape.period;omega
  have eq : plus (minus v.s.period v.k) (v.s.j i) = v.s.period-v.k+v.s.j i := by
    rw [plus_eq,minus_eq _ _ (by unfold base;omega),Nat.mod_add_mod]
    unfold base;omega
  have q := h.shape.period
  have m := reduce_eq b q.1 q.2.le
  rw [Nat.mod_eq_of_lt q.2] at m
  rw [sourceWord,eq]
  exact m

theorem address (h : Valid v) (hi : i < v.s.count) :
    plus (modWord (sourceWord v i) v.s.degree (inverse v.s.degree)) (minus i (v.s.j i)) =
      v.position i := by
  have b : v.src i < B := (Nat.mod_lt _ h.shape.period.1).trans h.shape.period.2
  rw [src_eq h,mod_eq b h.shape.degree h.shape.small.2.2.1]
  exact h.shape.location hi (Nat.mod_lt _ h.shape.degree)

def loaded (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  point 541 ([(235,v.src i),(247,v.s.atWord v.x (v.position i)),
    (146,v.s.q i%B),(151,(Wide.mu (v.s.q i)).2)] ++ v.regs L i)

theorem coeffLoad (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (ev : v.eval = false) :
    Through P t R W M (modes v L i) M (loaded v L i) := by
  have u := source (d.io t) r
  have p := h.coeff hi
  have index := congrArg some (src_eq h i)
  have w := isFour h.shape.width_lt
  simp only [modes,ev,Bool.false_eq_true,ite_false]
  rcases h.shape.width with width|width
  · have take := congrArg some (w.trans (decide_eq_true width))
    have read := u.genericAt (v:=v.s.matrix v.x) 1 rfl p (j:=2) width (by decide)
    have read := move read (congrArg (fun z => IntOp.ptr (L.inAddrs 1) z 2) (address h hi))
    refine through (path:=.block 17 [.load (L.inAddrs 1)] (.branch true
      (.block 3 [.load (v.s.atWord v.x (v.position i))] (.branch true .stop)))) (d.code t) ?_
    exact path%[8,u.input 1,8,take,2,read,rfl,rfl,rfl,index,kept% 24]
  · have take := congrArg some (w.trans (decide_eq_false (by omega)))
    have read := u.genericAt (v:=v.s.matrix v.x) 1 rfl p (j:=3) width (by decide)
    have read := move read (congrArg (fun z => IntOp.ptr (L.inAddrs 1) z 3) (address h hi))
    refine through (path:=.block 17 [.load (L.inAddrs 1)] (.branch false (.branch true
      (.block 3 [.load (v.s.atWord v.x (v.position i))] .stop)))) (d.code t) ?_
    exact path%[8,u.input 1,8,take,rfl,2,read,rfl,rfl,index,kept% 24]

theorem coeff (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (ev : v.eval = false) :
    Through P t R W M (modes v L i) M (finalValue v L i) := by
  refine (coeffLoad h d hi r ev).chain ?_
  have b : v.src i < B := (Nat.mod_lt _ h.shape.period.1).trans h.shape.period.2
  have test := IntOp.lt_branch b h.shape.small.2.2.1
  have q := h.shape.q i
  have raw := norm_eq (h.shape.at_lt v.x (v.position i)) q.1 q.2
  by_cases z : v.src i < v.s.degree
  · have take := congrArg some (test.trans (decide_eq_true z))
    have val := congrArg some (raw.trans
      (show _ = v.value i by simp [Input.value,ev,Input.coeff,z]))
    refine through (path:=.block 7 [] (.branch true .stop)) (d.code t) ?_
    exact path%[7,take,rfl,rfl,val,kept% 21]
  · have take := congrArg some (test.trans (decide_eq_false z))
    have a := congrArg (fun x => negWord x (v.s.q i%B)) raw
    have val := congrArg some ((a.trans (neg_eq (Nat.mod_lt _ q.1) q.2)).trans
      (show _ = v.value i by simp [Input.value,ev,Input.coeff,z]))
    refine through (path:=.block 7 [] (.branch false (.block 3 [] .stop))) (d.code t) ?_
    exact path%[7,take,3,rfl,rfl,val,kept% 21]

end SigabaNeo.Lattices.GPU.Runtime.Monomial

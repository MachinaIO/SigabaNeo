import SigabaNeoStd.Lattices.GPU.Runtime.AutomorphismArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Automorphism
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5800000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! Reduction of the substituted exponent in each of the two bases. -/

def evaluated (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  let n := AluOp.apply (.setp .eq 64 true) [v.s.degree,1]
  if v.s.width = 4 then point 155 ([(130,v.e i),(63,v.s.j i),(66,n)] ++ v.regs L 57 i)
  else point 429 ([(352,v.e i),(286,v.s.j i),(289,n)] ++ v.regs L 280 i)

def coeff (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  if v.s.width = 4 then
    point 255 ([(203,v.target i),(63,v.s.j i),(212,v.s.limb i)] ++ v.regs L 57 i)
  else point 529 ([(425,v.target i),(286,v.s.j i),(434,v.s.limb i)] ++ v.regs L 280 i)

def jWord (v : Input) (i : ℕ) := modWord i v.s.degree (inverse v.s.degree)

theorem index_eq (h : Valid v) (hi : i < v.s.count) : jWord v i = v.s.j i :=
  mod_eq (hi.trans (h.limit.trans (by decide))) h.shape.degree h.shape.small.2.2.1

theorem evalIndex (h : Valid v) (hi : i < v.s.count) (ev : v.eval = true) :
    Wide.product (BitReverse.order v.s.degree (jWord v i)) v.k v.s.period = v.e i := by
  rw [index_eq h hi,h.shape.order (h.radix ev),Wide.product_eq
    ((Shape.exponent_lt (h.radix ev) i).trans h.shape.period.2)
    (k_lt v) h.shape.period.1 h.shape.period.2.le]
  rfl

theorem coeffIndex (h : Valid v) (hi : i < v.s.count) :
    Wide.product (jWord v i) v.k v.s.period = v.target i := by
  rw [index_eq h hi,Wide.product_eq ((h.shape.j i).trans h.shape.small.2.2.1)
    (k_lt v) h.shape.period.1 h.shape.period.2.le]
  rfl

theorem evalIndexRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (ev : v.eval = true) :
    Through P t R W M ((v.cycle L).body i) M (evaluated v L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have mode := u.fixed (j:=0) args rfl (bool_lt v.eval)
  have take := congrArg some ((flag v.eval).trans (decide_eq_false (by simp [ev])))
  have j := congrArg some (index_eq h hi)
  have e := evalIndex h hi ev
  rw [Wide.product,Wide.reduce,Nat.mod_eq_of_lt h.shape.period.2] at e
  have value := congrArg some e
  by_cases w : v.s.width = 4
  · simp only [evaluated,Input.cycle,ite_eq_left w]
    refine through (path:=.block 8 [.load v.eval.toNat] (.branch false (.block 80 []
      .stop))) (d.code t) ?_
    exact path%[6,mode,1,take,80,rfl,rfl,value,j,rfl,kept% 17]
  · simp only [evaluated,Input.cycle,ite_eq_right w]
    refine through (path:=.block 8 [.load v.eval.toNat] (.branch false (.block 80 []
      .stop))) (d.code t) ?_
    exact path%[6,mode,1,take,80,rfl,rfl,value,j,rfl,kept% 17]

theorem coeffIndexRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (ev : v.eval = false) :
    Through P t R W M ((v.cycle L).body i) M (coeff v L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have mode := u.fixed (j:=0) args rfl (bool_lt v.eval)
  have take := congrArg some ((flag v.eval).trans (decide_eq_true ev))
  have j := congrArg some (index_eq h hi)
  have e := coeffIndex h hi
  rw [Wide.product,Wide.reduce,Nat.mod_eq_of_lt h.shape.period.2] at e
  have value := congrArg some e
  have limb := congrArg some (Regs.limb h.shape (hi.trans (h.limit.trans (by decide))))
  by_cases w : v.s.width = 4
  · simp only [coeff,Input.cycle,ite_eq_left w]
    refine through (path:=.block 8 [.load v.eval.toNat] (.branch true (.block 83 []
      .stop))) (d.code t) ?_
    exact path%[6,mode,1,take,83,rfl,rfl,value,j,limb,kept% 17]
  · simp only [coeff,Input.cycle,ite_eq_right w]
    refine through (path:=.block 8 [.load v.eval.toNat] (.branch true (.block 83 []
      .stop))) (d.code t) ?_
    exact path%[6,mode,1,take,83,rfl,rfl,value,j,limb,kept% 17]

end SigabaNeo.Lattices.GPU.Runtime.Automorphism

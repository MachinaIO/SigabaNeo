import SigabaNeoStd.Lattices.GPU.Runtime.IntegerState

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

theorem select (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (r : Accesses P.init M R) :
    Through P t R W M (v.cleared L i) M (v.positioned L i) := by
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have gather := u.byOffset (j:=2) args rfl (bool_lt v.gather)
  have test := BitOps.flag v.gather
  have idx := mod_eq (h.i64 hi) h.length h.small.2
  cases mode : v.gather
  · have take := congrArg some (test.trans (decide_eq_true mode))
    have val : plus (modWord i v.length (inverse v.length)) v.start = v.pos i := by
      have lt := h.pos64 i
      rw [idx,plus_eq]
      simp only [Input.pos,mode,Bool.false_eq_true,ite_false] at lt ⊢
      exact Nat.mod_eq_of_lt lt
    refine through (path:=.block 8 [.load v.gather.toNat] (.branch true (.block 1 []
      .stop))) (d.code t) ?_
    exact path%[gather,7,take,1,rfl,rfl,congrArg some val,kept% 25]
  · have take := congrArg some (test.trans (decide_eq_false (by simp [mode])))
    let port : Fin v.arity := ⟨1,by simp [Input.arity,mode]⟩
    have ptr := u.input port
    have data := u.readAt (v:=v.positions) port rfl (Nat.mod_lt i h.length) (j:=3) rfl (by decide)
    have read := move data (congrArg (fun z => IntOp.ptr (L.inAddrs port) z 3) idx)
    have val : v.positions.get (i%v.length) = v.pos i := by simp [Input.pos,mode]
    refine through (path:=.block 8 [.load v.gather.toNat] (.branch false
      (.block 5 [.load (L.inAddrs port),.load (v.positions.get (i%v.length))] (.branch true
      .stop)))) (d.code t) ?_
    exact path%[gather,7,take,ptr,3,read,rfl,rfl,rfl,congrArg some val,kept% 25]

theorem positionTest (h : Valid v) (i : ℕ) :
    IntOp.taken (geU 64 (v.pos i) v.s.degree) = decide (v.s.degree ≤ v.pos i) := by
  rw [geU_eq (h.pos64 i) h.shape.small.2.2.1,taken_bit]

theorem invalid (h : Valid v) (d : Device v.call P L code) (bad : ¬v.pos i < v.s.degree) :
    Through P t R W M (v.positioned L i) M (v.exitRow L i) := by
  have take := congrArg some ((positionTest h i).trans (decide_eq_true (Nat.le_of_not_lt bad)))
  refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
  exact path%[1,take,rfl,rfl,kept% 20]

theorem prepare (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (ok : v.pos i < v.s.degree) (r : Accesses P.init M R) :
    Through P t R W M (v.positioned L i) M (v.converting L i) := by
  have u := Regs.source (d.io t) r
  have take := congrArg some ((positionTest h i).trans (decide_eq_false (Nat.not_le.mpr ok)))
  have row := congrArg (fun z => some (low z v.s.limbs)) (div_eq (h.i64 hi) h.length h.small.2)
  refine through (path:=.block 1 [] (.branch false (.block 6 [.load (L.inAddrs 0)] (.branch false
    .stop)))) (d.code t) ?_
  exact path%[1,take,1,u.input 0,4,rfl,rfl,rfl,rfl,rfl,row,kept% 24]


end SigabaNeo.Lattices.GPU.Runtime.Integers

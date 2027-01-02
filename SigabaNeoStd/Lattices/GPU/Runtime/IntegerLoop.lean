import SigabaNeoStd.Lattices.GPU.Runtime.IntegerLoad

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

theorem startScratch (v : Input) (i j a : ℕ) :
    plus (plus a (B-8)) (scaled (plus (low i v.s.limbs) (j+1)) 3) =
      plus a (scaled (v.scratch i j) 3) := by
  simp only [records,Input.buf,low_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),base,
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  omega

theorem startSlot (v : Input) (j a : ℕ) :
    plus (plus a 104) (low (plus v.s.limbs (j+1)) 24) =
      Mixed.slot a v.origin j := by
  simp only [Mixed.slot,Input.origin,low_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),base,
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

theorem readPrevious (v : Input) (i j a : ℕ) :
    ofInt 64 (↑(plus a (scaled (plus (low i v.s.limbs) (j+1)) 3)) + (-8:ℤ)) =
      IntOp.ptr a (v.scratch i j) 3 := by
  rw [records,Input.buf,Regs.ptr_eq,plus_eq,scaled_eq (by decide),plus_eq,low_eq]
  simp only [base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  unfold ofInt;omega

theorem scratchAddress (v : Input) (i j a : ℕ) :
    offset (plus a (scaled (plus j (low i v.s.limbs)) 3)) 0 =
      IntOp.ptr a (v.scratch i j) 3 := by
  rw [shifted,records,Input.buf,Regs.ptr_eq,Regs.ptr_eq,plus_eq,low_eq,base,Nat.add_mod_mod,
    ← Nat.add_mod_mod a, Nat.mod_mul_mod,Nat.add_mod_mod,add_comm j]

theorem startEval (h : Valid v) (d : Device v.call P L code) (hk : k < v.s.limbs) :
    Through P t R W M (v.collected L i k) M (v.inner L i k k 0) := by
  have test := zero64 (hk.trans h.shape.small.2.2.2.1)
  rw [Input.collected,Input.inner,Input.colRegs]
  cases k with
  | zero =>
    rw [ite_eq_left rfl,Input.evaluated,Input.colRegs]
    have take := congrArg some (test.trans (decide_eq_true rfl))
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
      exact path%[1,take,rfl,rfl,kept% 35]
    · simp only [hw,ite_false]
      refine through (path:=.block 1 [] (.branch true (.block 1 [] .stop))) (d.code t) ?_
      exact path%[1,take,1,rfl,rfl,kept% 35]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    have take := congrArg some (test.trans (decide_eq_false (Nat.succ_ne_zero _)))
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.block 1 [] (.branch false (.block 2 [] .stop))) (d.code t) ?_
      exact path%[1,take,2,rfl,rfl,kept% 36]
    · simp only [hw,ite_false]
      have buf := congrArg some (startScratch v i j L.scratchAddr)
      have loc := congrArg some (startSlot v j L.paramsAddr)
      refine through (path:=.block 1 [] (.branch false (.block 10 [] .stop))) (d.code t) ?_
      exact path%[1,take,10,rfl,rfl,rfl,rfl,buf,loc,kept% 34]


end SigabaNeo.Lattices.GPU.Runtime.Integers

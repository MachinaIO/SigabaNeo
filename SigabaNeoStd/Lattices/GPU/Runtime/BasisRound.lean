import SigabaNeoStd.Lattices.GPU.Runtime.BasisRoundStep

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

def optionalBit (x : ℕ) (b : Bool) :=
  let bit := IntOp.choose 1 0 (AluOp.apply (.setp .ne 64 true) [x,0])
  IntOp.choose x bit (AluOp.apply (.setp .eq 64 true) [b.toNat,0])

theorem optionalBit_eq (hx : x < B) (b : Bool) :
    optionalBit x b = if b then (decide (x ≠ 0)).toNat else x := by
  simp only [optionalBit,ne64 hx (by decide : 0 < B),eqFlag,choose_eq]
  cases b <;> cases decide (x ≠ 0) <;> rfl

theorem finishRound (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) (yes : v.mode = 3) (r : Accesses P.init M R) :
    Through P t R W M (v.roundedAt i k L) M (v.resultAt L i k) := by
  have args : v.call.params = v.s.params v.args := rfl
  have boolean := (Regs.source (d.io t) r).byOffset (j:=8) args rfl (bool_lt v.boolean)
  have b : v.rounded i k < B := (Nat.mod_lt _ (h.p hk).1).trans_le (h.p hk).2
  have e : optionalBit (sumWord (v.half i k (v.size i)).toNat
      (v.quot i k (v.size i)) (v.p k%B)) v.boolean = v.result i k := by
    rw [rounded_eq h hi hk,optionalBit_eq b,Input.result,ite_eq_left yes]
  refine through (path:=.block 11 [.load v.boolean.toNat] (.branch true .stop)) (d.code t) ?_
  exact path%[6,boolean,4,rfl,rfl,rfl,congrArg some e,kept% 35]

theorem roundedTarget (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) (yes : v.mode = 3) (r : Ready v P i M) :
    Through P t (v.access i) W M (v.chosen L i k) M (v.resultAt L i k) := by
  have endAt : v.roundHead i k (v.size i) L = v.roundedAt i k L := by simp [Input.roundHead]
  have path := Mixed.each (P:=P) (t:=t) (R:=v.access i) (W:=W) (M:=M) (n:=v.size i)
    (fun j => v.roundHead i k j L) (fun j hj =>
      (roundProduct h d hi hk hj (h.ordinary yes) r).chain
        ((roundDivide h d hi hk hj r.source).chain (roundNext h d hi hj)))
  rw [endAt] at path
  exact (chooseRound h d yes).chain ((roundStart h d hi).chain
    (path.chain (finishRound h d hi hk yes r.source)))


end SigabaNeo.Lattices.GPU.Runtime.Basis

import SigabaNeoStd.Lattices.GPU.Runtime.IntegerDecodeState
import SigabaNeoStd.Lattices.GPU.Runtime.MixedTraverse
import SigabaNeoStd.Lattices.GPU.Runtime.WordOps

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

theorem flagShift (hx : x < B) :
    BitOps.join (scaled 0 1) (shr x 63) = shr x 63 := by
  have e : shr x 63 < 2^1 := by rw [shr_eq hx (by decide)];omega
  rw [join_eq _ e (by decide),mul_zero,zero_add,Nat.mod_eq_of_lt (by omega)]

theorem halfUpdate (h : Valid v) (i : ℕ) (hk : k < v.s.limbs) :
    let x := v.remainder i k
    let y := (scaled x 1,BitOps.join (scaled 0 1) (shr x 63))
    asWord (pairTest .ge (Wide.bump y (v.half i k).toNat) (Mixed.radix (v.q k%B))) =
      (v.half i (k+1)).toNat := by
  have lt : v.remainder i k < B := (Nat.mod_lt _ (h.q hk).1).trans_le (h.q hk).2
  dsimp only
  rw [flagShift lt]
  exact (Mixed.flag_eq (h.q hk).1 (h.q hk).2 lt (v.half i k)).trans
    (congrArg Bool.toNat (((h.stream i).take hk.le).half_step v.plaintext).symm)

theorem nextLimb (h : Valid v) (d : Device v.call P L code) (hk : k < v.s.limbs)
    (r : Accesses P.init M R) :
    Through P t R W M (v.divided i k L) M (v.decoding i (k+1) L) := by
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have idx := Mixed.lookup (b:=0) (i:=k) (j:=0) (head:=v.header) (tail:=v.multiplier)
    (m:=v.s.limbs) (src:=v.src) u (s:=v.s) rfl (origin_eq v) hk (by decide)
    ((h.index k hk).trans h.shape.small.2.2.2.1)
  have modulus := u.field args (h.index k hk) rfl
  have val := congrArg some (halfUpdate h i hk)
  have test := Mixed.next h.shape.small.2.2.2.1 hk
  rw [Input.decoding]
  split
  · rename_i more
    have take := congrArg some (test.trans (decide_eq_true more))
    have next := congrArg some (inc (more.trans h.shape.small.2.2.2.1))
    refine through (path:=.block 32 [.load ((v.src k).index),.load (v.q k%B)] (.branch true
      .stop)) (d.code t) ?_
    exact path%[15,idx,2,modulus,13,take,rfl,rfl,val,next,kept% 29]
  · rename_i last
    have take := congrArg some (test.trans (decide_eq_false last))
    have e : k+1 = v.s.limbs := by omega
    have finalCarry := val.trans (congrArg (fun k => some (v.half i k).toNat) e)
    refine through (path:=.block 32 [.load ((v.src k).index),.load (v.q k%B)] (.branch false
      (.branch true .stop))) (d.code t) ?_
    exact path%[15,idx,2,modulus,13,take,rfl,rfl,rfl,finalCarry,kept% 29]


end SigabaNeo.Lattices.GPU.Runtime.Integers

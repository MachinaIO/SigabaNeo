import SigabaNeoStd.Lattices.GPU.Runtime.BasisDigit

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 9700000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

def cache (v : Input) (M : Mem) (i k : ℕ) :=
  Storage.cache M (v.buf i) v.length k (v.digit i k)

theorem carrySign (h : Valid v) (hi : i < v.work) (hk : k < v.size i) :
    Mixed.flag (v.q i k%B) (v.digit i k) (v.negative i k).toNat =
      (v.negative i (k+1)).toNat :=
  (Mixed.flag_eq (h.q hi hk).1 (h.q hi hk).2 (h.digit64 hi hk) (v.negative i k)).trans
    (congrArg Bool.toNat (((h.stream hi).take hk).sign_step).symm)

theorem saveDigit (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (no : v.weighted = false) (hk : k < v.size i) :
    Through P t R (v.own i) M (v.recovered L i k) (cache v M i k) (v.current L i (k+1)) := by
  let after := cache v M i k
  have put := Storage.store (d.io t) (fitsBuf h hi no hk) (ownBuf v i hk) M
    (bufAt v L i k no) (rfl : v.digit i k = _)
  have test := Mixed.next (h.size64 hi) hk
  have sign := congrArg some (carrySign h hi hk)
  rw [Input.recovered,Input.current,Input.digitRegs]
  by_cases more : k+1 < v.size i
  · rw [ite_eq_left more,Input.digitRegs]
    have next := congrArg some (inc (more.trans (h.size64 hi)))
    have take := congrArg some (test.trans (decide_eq_true more))
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.block 27 [.store after] (.branch true .stop)) (d.code t) ?_
      exact path%[put,26,take,rfl,rfl,next,sign,kept% 34]
    · simp only [hw,ite_false]
      refine through (path:=.block 27 [.store after] (.branch true .stop)) (d.code t) ?_
      exact path%[put,26,take,rfl,rfl,next,sign,kept% 35]
  · rw [ite_eq_right more]
    have take := congrArg some (test.trans (decide_eq_false more))
    have e : k+1 = v.size i := by omega
    have last := sign.trans (congrArg (fun j => some (v.negative i j).toNat) e)
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.block 27 [.store after] (.branch false (.branch true
        .stop))) (d.code t) ?_
      exact path%[put,26,take,rfl,rfl,rfl,last,kept% 32]
    · simp only [hw,ite_false]
      refine through (path:=.block 27 [.store after] (.branch false .stop)) (d.code t) ?_
      exact path%[put,26,take,rfl,rfl,last,kept% 32]


end SigabaNeo.Lattices.GPU.Runtime.Basis

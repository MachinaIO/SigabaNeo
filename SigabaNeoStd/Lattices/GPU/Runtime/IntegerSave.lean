import SigabaNeoStd.Lattices.GPU.Runtime.IntegerDigit
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerLoop

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8500000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

def cache (v : Input) (M : Mem) (i k : ℕ) := Storage.cache M (v.buf i) 1 k (v.digit i k)

theorem keepCache (v : Input) (M : Mem) (i k : ℕ) {o w a : ℕ}
    (h : Word.At M 6 o w a) : Word.At (cache v M i k) 6 o w a := by
  refine h.agree (fun l hl => Word.frame l ?_)
  rcases hl with ⟨_,_,rfl⟩
  rintro ⟨_,_,e⟩
  cases e

theorem keepWords (v : Input) (M : Mem) (i k : ℕ) (h : words v M i x) :
    words v (cache v M i k) i x :=
  ⟨keepCache v M i k h.1,fun j hj => keepCache v M i k (h.2 j hj)⟩

theorem saveDigit (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.s.limbs) :
    Through P t R (v.own i) M (v.recovered L i k) (cache v M i k) (v.current L i (k+1)) := by
  let after := cache v M i k
  have put := Storage.store (d.io t) (fitsBuf hi hk) (ownBuf v i hk) M
    (scratchAddress v i k L.scratchAddr) (rfl : v.digit i k = _)
  have test := Mixed.next h.shape.small.2.2.2.1 hk
  rw [Input.recovered,Input.current]
  by_cases more : k+1 < v.s.limbs
  · rw [ite_eq_left more]
    have next := congrArg some (inc (more.trans h.shape.small.2.2.2.1))
    have take := congrArg some (test.trans (decide_eq_true more))
    by_cases hw : v.s.width = 4
    · simp only [hw,ite_true]
      refine through (path:=.block 6 [.store after] (.branch true .stop)) (d.code t) ?_
      exact path%[3,put,2,take,rfl,rfl,next,kept% 27]
    · simp only [hw,ite_false]
      refine through (path:=.block 6 [.store after] (.branch true .stop)) (d.code t) ?_
      exact path%[3,put,2,take,rfl,rfl,next,kept% 27]
  · rw [ite_eq_right more]
    have take := congrArg some (test.trans (decide_eq_false more))
    split
    ·
      refine through (path:=.block 6 [.store after] (.branch false (.branch true
        .stop))) (d.code t) ?_
      exact path%[3,put,2,take,rfl,rfl,rfl,kept% 27]
    ·
      refine through (path:=.block 6 [.store after] (.branch false .stop)) (d.code t) ?_
      exact path%[3,put,2,take,rfl,rfl,kept% 27]


end SigabaNeo.Lattices.GPU.Runtime.Integers

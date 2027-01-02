import SigabaNeoStd.Lattices.GPU.Runtime.IntegerDecodeState
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerEval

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

open LongWord

theorem multiplyStep (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (yes : v.decode = true) (hk : k < v.s.limbs) (hj : j < v.words)
    (w : Window v P i (v.numerator i k) (v.quot i k) j M) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.multiplying i k L j) N
      (v.multiplying i k L (j+1)) ∧ Window v P i (v.numerator i k) (v.quot i k) (j+1) N := by
  let after := replace v M i j (part (v.numerator i k) j)
  refine ⟨after,?_,w.up⟩
  have digit := Storage.load (d.io t) (fitsBuf hi hk) (R:=v.access i)
    (fun l b => .inr (ownBuf v i hk l b)) (w.1.saved k hk) (scratchAddress v i k L.scratchAddr)
  have factor := multiplier d t yes hj w.1.source
  have data := read h d t hi hj (w.above hj) (fromStart v L i j)
  have value := LongWord.full (digit64 h i hk) v.plaintext (v.quot i k) j
  have put := write h d t hi hj M (fromStart v L i j) (congrArg Prod.fst value)
  have carry := congrArg some (congrArg Prod.snd value)
  have lim := Nat.lt_of_succ_lt h.small.1
  have test := Mixed.next lim hj
  rw [Input.multiplying,ite_eq_left hj,Input.multiplying]
  split
  · rename_i more
    have take := congrArg some (test.trans (decide_eq_true more))
    have next := congrArg some (inc (more.trans lim))
    refine through (path:=
      .block 36 [.load (v.digit i k),.load (part v.plaintext j),.load (part (v.quot i k) j),.store after]
      (.branch true .stop)) (d.code t) ?_
    exact path%[digit,3,factor,4,data,23,put,2,take,rfl,rfl,next,carry,kept% 32]
  · rename_i last
    have take := congrArg some (test.trans (decide_eq_false last))
    have e : j+1 = v.words := by omega
    have finalCarry := carry.trans (congrArg (fun j => some (v.overflow i k j)) e)
    refine through (path:=
      .block 36 [.load (v.digit i k),.load (part v.plaintext j),.load (part (v.quot i k) j),.store after]
      (.branch false .stop)) (d.code t) ?_
    exact path%[digit,3,factor,4,data,23,put,2,take,rfl,rfl,finalCarry,kept% 32]

theorem multiplyAll (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (yes : v.decode = true) (hk : k < v.s.limbs)
    (u : Ready v P i M) (out : words v M i (v.quot i k)) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.decoding i k L) N (v.dividing i k L v.words) ∧
      Window v P i (v.numerator i k) (v.quot i (k+1)) v.words N := by
  have start : Through P t (v.access i) (v.own i) M (v.decoding i k L) M
      (v.multiplying i k L 0) := by
    rw [Input.decoding,ite_eq_left hk,Input.multiplying,ite_eq_left h.words]
    refine through (path:=.block 5 [] .stop) (d.code t) ?_
    exact path%[5,rfl,rfl,kept% 34]
  obtain ⟨N,path,w⟩ := loopMemory (P:=P) (t:=t) (R:=v.access i) (W:=v.own i)
    (v.multiplying i k L) (Window v P i (v.numerator i k) (v.quot i k))
    (Nat.zero_le v.words) (lowEnd u out _)
    (fun _ _ hj _ hw => multiplyStep h d hi yes hk hj hw)
  have endAt : v.multiplying i k L v.words = v.multiplied i k L := by
    simp [Input.multiplying]
  rw [endAt] at path
  refine ⟨N,start.chain (path.chain ?_),highEnd w.1 w.atHigh _⟩
  rw [Input.dividing,ite_eq_right h.words.ne']
  have top := congrArg some (carry_top h i yes hk)
  refine through (path:=.block 5 [] .stop) (d.code t) ?_
  exact path%[5,rfl,rfl,rfl,top,kept% 33]


end SigabaNeo.Lattices.GPU.Runtime.Integers

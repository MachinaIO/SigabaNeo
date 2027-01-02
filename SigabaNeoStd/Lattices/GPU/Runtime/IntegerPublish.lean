import SigabaNeoStd.Lattices.GPU.Runtime.IntegerResult
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerDecode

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

theorem flushStep (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hj : j < v.words) (w : Window v P i 0 (v.nearest i) j M) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.clearing i L j) N
      (v.clearing i L (j+1)) ∧ Window v P i 0 (v.nearest i) (j+1) N := by
  let after := replace v M i j 0
  have e : LongWord.part 0 j = 0 := by simp [LongWord.part,Digits.digit]
  have out := w.up
  rw [e] at out
  refine ⟨after,?_,out⟩
  have put := write h d t hi hj M (fromStart v L i j) (rfl : 0 = 0)
  have lim := Nat.lt_of_succ_lt h.small.1
  have test := Mixed.next lim hj
  rw [Input.clearing,ite_eq_left hj,Input.clearing]
  split
  · rename_i more
    have take := congrArg some (test.trans (decide_eq_true more))
    have next := congrArg some (inc (more.trans lim))
    refine through (path:=.block 5 [.store after] (.branch true .stop)) (d.code t) ?_
    exact path%[2,put,2,take,rfl,rfl,next,kept% 33]
  · rename_i last
    have take := congrArg some (test.trans (decide_eq_false last))
    refine through (path:=.block 5 [.store after] (.branch false .stop)) (d.code t) ?_
    exact path%[2,put,2,take,rfl,rfl,kept% 32]

theorem flushEnd (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) :
    Through P t R (v.own i) M (v.writing i L)
      (replace v M i 0 (v.firstBit i).toNat) (v.exitRow L i) := by
  let after := replace v M i 0 (v.firstBit i).toNat
  have put := write h d t hi h.words M (shifted (L.outAddrs 0) (v.out i+1))
    (result_eq (v.sameAs i v.words) v.boolean (v.nonzeroAt i v.words))
  refine through (path:=.block 6 [.store after] .stop) (d.code t) ?_
  exact path%[5,put,rfl,rfl,kept% 20]

theorem publish (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (yes : v.decode = true) (r : Ready v P i M) (o : words v M i (v.nearest i)) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.checked i L) N (v.exitRow L i) ∧
      words v N i (v.decoded i) := by
  have test : shouldKeep (v.sameAs i v.words) v.boolean = !v.flush i := keepTest ..
  rw [decoded_eq h yes]
  split
  · rename_i clear
    have start : Through P t (v.access i) (v.own i) M (v.checked i L) M
        (v.clearing i L 0) := by
      have take := congrArg some (test.trans (by simp [clear] : (!v.flush i) = false))
      have f := congrArg some (nzFlag v.boolean)
      rw [Input.clearing,ite_eq_left h.words]
      refine through (path:=.block 4 [] (.branch false (.branch false (.block 2 []
        .stop)))) (d.code t) ?_
      exact path%[4,take,rfl,2,rfl,rfl,rfl,rfl,f,kept% 31]
    obtain ⟨N,path,w⟩ := loopMemory (P:=P) (t:=t) (R:=v.access i) (W:=v.own i)
      (v.clearing i L) (Window v P i 0 (v.nearest i))
      (Nat.zero_le v.words) (lowEnd r o _) (fun _ _ hj _ hw => flushStep h d hi hj hw)
    have last : v.clearing i L v.words = v.writing i L := by simp [Input.clearing]
    rw [last] at path
    exact ⟨_,start.chain (path.chain (flushEnd h d hi)),setBit w.atHigh _⟩
  · rename_i keep
    refine ⟨M,?_,o⟩
    have take := congrArg some (test.trans (by simp [keep] : (!v.flush i) = true))
    refine through (path:=.block 4 [] (.branch true .stop)) (d.code t) ?_
    exact path%[4,take,rfl,rfl,kept% 20]

theorem decode (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (yes : v.decode = true) (r : Ready v P i M) (o : words v M i 0) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.converted L i) N (v.exitRow L i) ∧
      words v N i (v.decoded i) := by
  obtain ⟨A,path,u,quot⟩ := decodeLimbs (t:=t) h d hi yes r o
  obtain ⟨C,more,n,nearest⟩ := roundAll (t:=t) h d hi yes u quot
  obtain ⟨N,done,out⟩ := publish (t:=t) h d hi yes n nearest
  exact ⟨N,path.chain (more.chain done),out⟩


end SigabaNeo.Lattices.GPU.Runtime.Integers

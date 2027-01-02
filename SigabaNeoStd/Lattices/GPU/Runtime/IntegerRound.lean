import SigabaNeoStd.Lattices.GPU.Runtime.IntegerDecodeState
import SigabaNeoStd.Lattices.GPU.Runtime.LongRound
import SigabaNeoStd.Lattices.GPU.Runtime.MixedTraverse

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

namespace Input
variable (v : Input) (i : ℕ)
def before := v.quot i v.s.limbs
def bit := (v.half i v.s.limbs).toNat
def nearest := v.before i+v.bit i
def sameAs (j : ℕ) := LongWord.same (v.nearest i) v.plaintext j
def nonzeroAt (j : ℕ) := !(LongWord.same (v.nearest i) 0 j)
def checked (L : PtxHeapLayout v.arity 1) :=
  point 965 ([(746,(v.sameAs i v.words).toNat),(745,(v.nonzeroAt i v.words).toNat)] ++
    v.decodeRegs i L)
def roundingWord (L : PtxHeapLayout v.arity 1) (j : ℕ) :=
  if j < v.words then
    point 939 ([(749,j),(550,propagated (v.before i) (v.bit i) j),
      (747,(v.sameAs i j).toNat),(748,(v.nonzeroAt i j).toNat)] ++ v.decodeRegs i L)
  else v.checked i L
end Input

theorem shortBit (b : Bool) : AluOp.apply (.cvt 16 32 false) [b.toNat] = b.toNat := by
  cases b <;> rfl

theorem bit_le (v : Input) (i : ℕ) : v.bit i ≤ 1 := by
  rw [Input.bit];cases v.half i v.s.limbs <;> decide

theorem roundStep (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (yes : v.decode = true) (hj : j < v.words)
    (w : Window v P i (v.nearest i) (v.before i) j M) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.roundingWord i L j) N
      (v.roundingWord i L (j+1)) ∧ Window v P i (v.nearest i) (v.before i) (j+1) N := by
  let after := replace v M i j (part (v.nearest i) j)
  refine ⟨after,?_,w.up⟩
  have data := read h d t hi hj (w.above hj) (fromStart v L i j)
  have val := increment (v.before i) (v.bit i) j
  have put := write h d t hi hj M (fromStart v L i j) val
  have factor := multiplier d t yes hj w.up.1.source
  have eq := (congrArg (fun z => matchWord (v.sameAs i j).toNat z (part v.plaintext j)) val).trans
    (matching (v.nearest i) v.plaintext j)
  have nz := (congrArg (fun z => IntOp.choose 1 0 (nzPred (v.nonzeroAt i j).toNat z)) val).trans
    (nonzeroWord (v.nearest i) j)
  have lim := Nat.lt_of_succ_lt h.small.1
  have test := Mixed.next lim hj
  rw [Input.roundingWord,ite_eq_left hj,Input.roundingWord]
  split
  · rename_i more
    have take := congrArg some (test.trans (decide_eq_true more))
    have next := congrArg some (inc (more.trans lim))
    have carry := congrArg some (propagate (bit_le v i) (v.before i) j)
    refine through (path:=
      .block 23 [.load (part (v.before i) j),.store after,.load (part v.plaintext j)]
      (.branch true .stop)) (d.code t) ?_
    exact path%[2,data,1,put,7,factor,10,take,rfl,rfl,next,carry,congrArg some eq,congrArg some nz,
      kept% 29]
  · rename_i last
    have take := congrArg some (test.trans (decide_eq_false last))
    have e : j+1 = v.words := by omega
    have all := eq.trans (congrArg (fun z => (v.sameAs i z).toNat) e)
    have equal := congrArg some ((congrArg (fun z => AluOp.apply (.cvt 16 32 false) [z])
      all).trans (shortBit (v.sameAs i v.words)))
    have any := congrArg some (nz.trans (congrArg (fun z => (v.nonzeroAt i z).toNat) e))
    refine through (path:=
      .block 23 [.load (part (v.before i) j),.store after,.load (part v.plaintext j)]
      (.branch false (.block 2 [] .stop))) (d.code t) ?_
    exact path%[2,data,1,put,7,factor,10,take,2,rfl,rfl,equal,any,kept% 29]

theorem roundAll (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (yes : v.decode = true) (r : Ready v P i M) (o : words v M i (v.before i)) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.rounding i L) N (v.checked i L) ∧
      Ready v P i N ∧ words v N i (v.nearest i) := by
  have start : Through P t (v.access i) (v.own i) M (v.rounding i L) M
      (v.roundingWord i L 0) := by
    rw [Input.roundingWord,ite_eq_left h.words]
    refine through (path:=.block 2 [] (.branch false (.block 3 [] .stop))) (d.code t) ?_
    exact path%[2,rfl,3,rfl,rfl,kept% 33]
  obtain ⟨N,path,w⟩ := loopMemory (P:=P) (t:=t) (R:=v.access i) (W:=v.own i)
    (v.roundingWord i L) (Window v P i (v.nearest i) (v.before i))
    (Nat.zero_le v.words) (lowEnd r o _)
    (fun _ _ hj _ hw => roundStep h d hi yes hj hw)
  have endAt : v.roundingWord i L v.words = v.checked i L := by simp [Input.roundingWord]
  rw [endAt] at path
  exact ⟨N,start.chain path,w.1,w.atHigh⟩


end SigabaNeo.Lattices.GPU.Runtime.Integers

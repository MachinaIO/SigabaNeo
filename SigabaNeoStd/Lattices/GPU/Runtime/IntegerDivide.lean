import SigabaNeoStd.Lattices.GPU.Runtime.IntegerDecodeState
import SigabaNeoStd.Lattices.GPU.Runtime.MixedTraverse

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 11000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

open LongWord

theorem atQuotient (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.s.limbs) (hj : j < v.words)
    (w : Window v P i (v.numerator i k) (v.quot i (k+1)) (j+1) M) :
    Through P t (v.access i) W M (v.dividing i k L (j+1)) M (v.division i k L j) := by
  have u := Regs.source (d.io t) w.1.source
  have args : v.call.params = v.s.params v.args := rfl
  have idx := Mixed.lookup (b:=0) (i:=k) (j:=0) (head:=v.header) (tail:=v.multiplier)
    (m:=v.s.limbs) (src:=v.src) u (s:=v.s) rfl (origin_eq v) hk (by decide)
    ((h.index k hk).trans h.shape.small.2.2.2.1)
  have modulus := u.field args (h.index k hk) rfl
  have eq := congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 3) (slot_eq h hi hj)
  have data := read h d t hi hj (w.below hj) eq
  rw [Input.dividing,ite_eq_right (Nat.succ_ne_zero _)]
  refine through (path:=
    .block 9 [.load (part (v.numerator i k) j),.load ((v.src k).index),.load (v.q k%B)]
    .stop) (d.code t) ?_
  exact path%[4,data,idx,2,modulus,rfl,rfl,kept% 39]

theorem divideWord (h : Valid v) (d : Device v.call P L code) (hk : k < v.s.limbs)
    (r : Accesses P.init M R) :
    Through P t R W M (v.division i k L j) M (v.quotient i k L j) := by
  have test := zero64 (Nat.mod_lt (v.q k) (by decide : 0 < B))
  have next := congrArg (fun z => part z j) (advance h i hk)
  obtain ⟨pos,lim⟩ := h.q hk
  rcases Nat.eq_or_lt_of_le lim with e|lt
  · have take := congrArg some (test.trans (decide_eq_true (by rw [e,Nat.mod_self])))
    obtain ⟨a,b⟩ := LongWord.fullBase (v.numerator i k) j
    rw [← e] at a b
    have q := congrArg some (a.trans next.symm)
    have rem := congrArg some b
    refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
    exact path%[1,take,rfl,rfl,q,rem,kept% 34]
  · have take := congrArg some (test.trans (decide_eq_false (by
      rw [Nat.mod_eq_of_lt lt];exact pos.ne')))
    have args : v.call.params = v.s.params v.args := rfl
    have mu := (Regs.source (d.io t) r).pair args (h.index k hk) rfl
    rw [Input.division,Nat.mod_eq_of_lt lt]
    rw [Nat.mod_eq_of_lt lt] at take
    have e := LongWord.divide pos lt (v.numerator i k) j
    have q := congrArg some ((congrArg Prod.fst e).trans next.symm)
    have rem := congrArg some (congrArg Prod.snd e)
    refine through (path:=.block 1 [] (.branch false
      (.block 84 [.load ((Wide.mu (v.q k)).2),.load ((Wide.mu (v.q k)).1)] .stop))) (d.code t) ?_
    exact path%[1,take,4,mu.2,2,mu.1,76,rfl,rfl,q,rem,kept% 34]

theorem storeQuotient (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hj : j < v.words) :
    Through P t R (v.own i) M (v.quotient i k L j)
      (replace v M i j (part (v.quot i (k+1)) j)) (v.dividing i k L j) := by
  let after := replace v M i j (part (v.quot i (k+1)) j)
  have eq := congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 3) (slot_eq h hi hj)
  have put := write h d t hi hj M eq (rfl : part (v.quot i (k+1)) j = _)
  have fit : j+1 < B := (Nat.succ_lt_succ hj).trans h.small.1
  have test := Mixed.prevNonzero fit
  rw [Input.dividing]
  split
  · rename_i e
    have rem : v.remAt i k j = v.remainder i k := by
      rw [Input.remAt,LongWord.rest,e,pow_zero,Nat.div_one];rfl
    have take := congrArg some (test.trans (decide_eq_false (not_not.mpr e)))
    refine through (path:=.block 5 [.store after] (.branch false .stop)) (d.code t) ?_
    exact path%[1,put,3,take,rfl,rfl,congrArg some rem,kept% 33]
  · rename_i ne
    have take := congrArg some (test.trans (decide_eq_true ne))
    refine through (path:=.block 5 [.store after] (.branch true .stop)) (d.code t) ?_
    exact path%[1,put,3,take,rfl,rfl,congrArg some (dec fit),kept% 34]


end SigabaNeo.Lattices.GPU.Runtime.Integers

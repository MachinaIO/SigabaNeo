import SigabaNeoStd.Lattices.GPU.Runtime.IntegerWindow
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerConvert

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7800000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

open LongWord

/-! Reconstruct from most to least significant mixed-radix digit.
Each Horner step sweeps the entire output, carrying one word. -/

namespace Input
variable (v : Input) (L : PtxHeapLayout v.arity 1) (i k : ℕ)
def downRegs : Bindings := (549,v.out i+1)::v.frame L i
def down := if k = 0 then v.exitRow L i else point 872 ((697,k)::v.downRegs L i)
def grown := point 910 ((698,k)::v.downRegs L i)
def growing (x j : ℕ) :=
  if j < v.words then point 880 ([(703,j),(702,transfer (v.q k) x 0 (v.digit i k) j),
    (705,Mixed.slot L.paramsAddr v.origin k),(698,k)] ++ v.downRegs L i)
  else v.grown L i k
end Input

theorem expandStart (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (no : v.decode = false) (r : Accesses P.init M R) :
    Through P t R W M (v.converted L i) M (v.down L i v.s.limbs) := by
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have mode := u.byOffset (j:=3) args rfl (bool_lt v.decode)
  have take := congrArg some ((BitOps.flag v.decode).trans (decide_eq_true no))
  rw [Input.down,ite_eq_right h.shape.limbs.ne']
  refine through (path:=.block 3 [.load v.decode.toNat] (.branch true (.block 1 [] (.branch false
    (.block 1 [] .stop))))) (d.code t) ?_
  exact path%[mode,2,take,1,rfl,1,rfl,rfl,rfl,congrArg some (outStart h hi),kept% 27]

theorem walkAddr (v : Input) (p k : ℕ) :
    plus (plus (v.argsPtr p) 104) (low (k+1) 24) = Mixed.slot p v.origin k := by
  simp only [Mixed.slot,Input.argsPtr,Input.origin,low_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),
    base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

theorem expandDigit (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.s.limbs) (u : Ready v P i M) (x : ℕ) :
    Through P t (v.access i) W M (v.down L i (k+1)) M (v.growing L i k x 0) := by
  have data := Storage.load (d.io t) (fitsBuf hi hk) (R:=v.access i)
    (fun l w => .inr (ownBuf v i hk l w)) (u.saved k hk) (readPrevious v i k L.scratchAddr)
  have prev := congrArg some (dec (lt_of_le_of_lt hk h.shape.small.2.2.2.1 : k+1 < B))
  have loc := congrArg some (walkAddr v L.paramsAddr k)
  rw [Input.down,ite_eq_right (Nat.succ_ne_zero _),Input.growing,ite_eq_left h.words]
  refine through (path:=.block 8 [.load (v.digit i k)] .stop) (d.code t) ?_
  exact path%[4,data,3,rfl,rfl,rfl,rfl,loc,prev,kept% 28]

theorem expandStep (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.s.limbs) (hj : j < v.words)
    (w : Window v P i (v.q k*x+v.digit i k) x j M) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.growing L i k x j) N
      (v.growing L i k x (j+1)) ∧ Window v P i (v.q k*x+v.digit i k) x (j+1) N := by
  let after := replace v M i j (part (v.q k*x+v.digit i k) j)
  refine ⟨after,?_,w.up⟩
  have u := Regs.source (d.io t) w.1.source
  have args : v.call.params = v.s.params v.args := rfl
  have idx := Mixed.lookup (b:=0) (i:=k) (j:=0) (head:=v.header) (tail:=v.multiplier)
    (m:=v.s.limbs) (src:=v.src) u (s:=v.s) rfl (origin_eq v) hk (by decide)
    ((h.index k hk).trans h.shape.small.2.2.2.1)
  have modulus := u.field args (h.index k hk) rfl
  have val := LongWord.simple (h.q hk).1 (h.q hk).2 (digit64 h i hk) x j
  have data := read h d t hi hj (w.above hj) (fromOffset v L i j)
  have put := write h d t hi hj M (fromOffset v L i j) (congrArg Prod.fst val)
  have lim := Nat.lt_of_succ_lt h.small.1
  have test := Mixed.next lim hj
  rw [Input.growing,ite_eq_left hj,Input.growing]
  split
  · rename_i more
    have take := congrArg some (test.trans (decide_eq_true more))
    have next := congrArg some (inc (more.trans lim))
    have carry := congrArg some (congrArg Prod.snd val)
    refine through (path:=
      .block 29 [.load (part x j),.load ((v.src k).index),.load (v.q k%B),.store after]
      (.branch true .stop)) (d.code t) ?_
    exact path%[3,data,idx,2,modulus,18,put,2,take,rfl,rfl,next,carry,kept% 30]
  · rename_i last
    have take := congrArg some (test.trans (decide_eq_false last))
    refine through (path:=
      .block 29 [.load (part x j),.load ((v.src k).index),.load (v.q k%B),.store after]
      (.branch false .stop)) (d.code t) ?_
    exact path%[3,data,idx,2,modulus,18,put,2,take,rfl,rfl,kept% 29]

theorem expandNext (h : Valid v) (d : Device v.call P L code) (hk : k < v.s.limbs) :
    Through P t R W M (v.grown L i k) M (v.down L i k) := by
  have test := nonzero (hk.trans h.shape.small.2.2.2.1)
  rw [Input.down];split
  · rename_i e
    have take := congrArg some (test.trans (decide_eq_false (not_not.mpr e)))
    refine through (path:=.block 2 [] (.branch false (.branch true .stop))) (d.code t) ?_
    exact path%[2,take,rfl,rfl,rfl,kept% 20]
  · rename_i ne
    have take := congrArg some (test.trans (decide_eq_true ne))
    refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,kept% 29]


end SigabaNeo.Lattices.GPU.Runtime.Integers

import SigabaNeoStd.Lattices.GPU.Runtime.NttPower
import SigabaNeoStd.Lattices.GPU.Runtime.NttBus

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 9500000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

namespace Input
variable (v : Input)
def operand (p j i : ℕ) (b : Bool) := v.levels p j (v.pos j i b)
def weighted (p j i : ℕ) :=
  if v.inv then v.operand p j i true else v.operand p j i true*v.twist p j i%v.q p
def diff (p j i : ℕ) := (v.operand p j i false + v.q p - v.weighted p j i)%v.q p
def answer (p j i : ℕ) (side : Bool) := v.levels p (j+1) (v.pos j i side)
def four := AluOp.apply (.setp .eq 64 true) [v.s.width,4]
variable (L : PtxHeapLayout 1 1) (t : v.call.Id) (p j i : ℕ)

def pairData : Bindings :=
  [(267,L.outAddrs 0),(268,v.four),(139,v.twist p j i)] ++ v.atPair L t p j i
def inputs := point 341 ([(276,v.operand p j i true),(271,v.operand p j i false)] ++
  v.pairData L t p j i)
def sums := point 416 ([(276,v.weighted p j i),(271,v.operand p j i false)] ++
  v.pairData L t p j i)
def firstStore := point 426 ([(345,v.answer p j i false),(339,v.diff p j i)] ++
  v.pairData L t p j i)
def computed := point 435 ((339,v.diff p j i)::v.pairData L t p j i)
def secondStore := point 511 ([(339,v.answer p j i true),(350,L.outAddrs 0)] ++
  v.pairData L t p j i)
end Input

theorem operand_lt (h : Valid v) (p j i : ℕ) (side : Bool) :
    v.operand p j i side < v.q p := levels_lt h ..

theorem weighted_lt (h : Valid v) (p j i : ℕ) : v.weighted p j i < v.q p := by
  rw [Input.weighted]
  split
  · exact operand_lt h ..
  · exact Nat.mod_lt _ (h.modulus p).1

theorem twist_lt (h : Valid v) (p j i : ℕ) : v.twist p j i < B :=
  (Nat.mod_lt _ (h.modulus p).1).trans_le (h.modulus p).2

theorem operands (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (hj : j < v.n.log2) (hi : i < v.n/2) (r : Accesses P.init M (ro 1))
    (row : v.holdsRow M p (v.levels p j)) :
    Through P t (access (v.pair p j i)) W M (powered v L t p j i (v.twist p j i)) M
      (v.inputs L t p j i) := by
  have u := Regs.source (d.io t) (available (v:=v) r (v.pair p j i))
  have width := isFour h.shape.width_lt
  rcases h.shape.width with hw|hw
  · have take := congrArg some (width.trans (decide_eq_true hw))
    have read (s : Bool) := readOutput (j:=2) (t:=t) (R:=access (v.pair p j i)) h d hp
      (h.pair hj hi s) hw row (fun _ a => .inr ⟨s,a⟩) (.inl rfl)
    refine through (path:=.block 2 [.load (L.outAddrs 0)] (.branch true
      (.block 3 [.load (v.operand p j i false)] (.branch true (.branch true
      (.block 3 [.load (v.operand p j i true)] (.branch true .stop))))))) (d.code t) ?_
    exact path%[u.output,1,take,2,read false,rfl,take,2,read true,rfl,rfl,rfl,kept% 40]
  · have take := congrArg some (width.trans (decide_eq_false (by omega)))
    have read (s : Bool) := readOutput (j:=3) (t:=t) (R:=access (v.pair p j i)) h d hp
      (h.pair hj hi s) hw row (fun _ a => .inr ⟨s,a⟩) (.inl rfl)
    refine through (path:=.block 2 [.load (L.outAddrs 0)] (.branch false (.branch true
      (.block 3 [.load (v.operand p j i false)] (.branch false (.branch true
      (.block 3 [.load (v.operand p j i true)] .stop))))))) (d.code t) ?_
    exact path%[u.output,1,take,rfl,2,read false,take,rfl,2,read true,rfl,rfl,kept% 40]

theorem preMultiply (h : Valid v) (d : Device v.call P L code true) :
    Through P t R W M (v.inputs L t p j i) M (v.sums L t p j i) := by
  have q := h.modulus p
  cases inv : v.inv
  · have take := congrArg some ((taken_bit v.inv).trans inv)
    have val := congrArg some (Wide.product_eq ((operand_lt h p j i true).trans_le q.2)
      (twist_lt h p j i) q.1 q.2)
    simp only [Input.sums,Input.weighted,inv,Bool.false_eq_true,ite_false]
    refine through (path:=.branch false (.block 74 [] .stop)) (d.code t) ?_
    exact path%[take,74,rfl,rfl,val,kept% 39]
  · have take := congrArg some ((taken_bit v.inv).trans inv)
    simp only [Input.sums,Input.weighted,inv,↓reduceIte]
    refine through (path:=.branch true .stop) (d.code t) ?_
    exact path%[take,rfl,rfl,kept% 40]

theorem sumDiff (h : Valid v) (d : Device v.call P L code true) (hj : j < v.n.log2) :
    Through P t R W M (v.sums L t p j i) M (v.firstStore L t p j i) := by
  have u := operand_lt h p j i false
  have b := weighted_lt h p j i
  have q := (h.modulus p).2
  have add : sumWord (v.weighted p j i) (v.operand p j i false) (v.q p%B) =
      v.answer p j i false := by
    rw [sum_eq b u q,Input.answer,levels_at h hj];rfl
  have sub := sub_eq u b q
  refine through (path:=.block 10 [] .stop) (d.code t) ?_
  exact path%[10,rfl,rfl,congrArg some add,congrArg some sub,kept% 38]

theorem postMultiply (h : Valid v) (d : Device v.call P L code true) (hj : j < v.n.log2)
    (r : Accesses P.init M R) :
    Through P t R W M (v.computed L t p j i) M (v.secondStore L t p j i) := by
  have u := Regs.source (d.io t) r
  have q := h.modulus p
  have eq : v.answer p j i true =
      if v.inv then v.diff p j i*v.twist p j i%v.q p else v.diff p j i := by
    rw [Input.answer,levels_at h hj];rfl
  have flag := taken_bit (!v.inv)
  rw [Input.secondStore,eq]
  cases inv : v.inv
  · have take := congrArg some (flag.trans (show _ = true by simp [inv]))
    simp only [Bool.false_eq_true,ite_false]
    refine through (path:=.block 1 [.load (L.outAddrs 0)] (.branch true .stop)) (d.code t) ?_
    exact path%[u.output,take,rfl,rfl,kept% 40]
  · have take := congrArg some (flag.trans (show _ = false by simp [inv]))
    have lt : v.diff p j i < B := (Nat.mod_lt _ q.1).trans_le q.2
    have val := congrArg some (Wide.product_eq lt (twist_lt h p j i) q.1 q.2)
    simp only [↓reduceIte]
    refine through (path:=.block 1 [.load (L.outAddrs 0)] (.branch false (.block 74 []
      .stop))) (d.code t) ?_
    exact path%[u.output,take,74,rfl,rfl,val,kept% 39]


end SigabaNeo.Lattices.GPU.Runtime.Ntt

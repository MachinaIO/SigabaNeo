import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeTarget

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7400000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {d k j z : ℕ}

def settled (v : Input) (L : PtxHeapLayout 1 1) (i j k : ℕ) :=
  if k < v.stop i then v.current L i j k else v.between L i j

def addressAt (v : Input) (L : PtxHeapLayout 1 1) (i j k : ℕ) :=
  point 217 ([(199,v.dst i j k),(196,v.result i j k),(180,k)] ++ v.inner L i j)
def stored (v : Input) (L : PtxHeapLayout 1 1) (i j k : ℕ) :=
  point 231 ((180,k)::v.inner L i j)
def output (v : Input) (i j k : ℕ) (M : Mem) :=
  Word.put M 6 (v.width*v.dst i j k) v.width (v.result i j k)

theorem startWrite (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) (j : ℕ) :
    Through P t R W M (v.emit L i j) M (v.current L i j (v.first i)) := by
  have cmp := flag v.compact
  rw [Input.current]
  split
  · rename_i c
    have w := h.compact c
    have take := congrArg some (cmp.trans (decide_eq_false (by simp [c])))
    have large := congrArg some ((isFour h.fields.2.2.2).trans (decide_eq_false (by omega)))
    have ptr := congrArg some (compactAddr_eq h hi j (v.first i))
    have word := congrArg some (compact_eq h c i j (v.first i))
    refine through (path:=.block 1 [] (.branch false (.block 3 [] (.branch false (.branch true
      (.block 7 [] .stop)))))) (d.code t) ?_
    exact path%[1,take,3,large,rfl,7,rfl,rfl,rfl,ptr,word,kept% 37]
  · rename_i c
    have take := congrArg some (cmp.trans (decide_eq_true (by simp_all only [Bool.not_eq_true])))
    refine through (path:=.block 1 [] (.branch true (.block 1 [] .stop))) (d.code t) ?_
    exact path%[1,take,1,rfl,rfl,kept% 38]

theorem address (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) (hj : j < v.digits)
    (hk : k < v.limbs) (r : Accesses P.init M R) :
    Through P t R W M (v.regular L i j k) M (addressAt v L i j k) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have q := move (u.arg args (entries h hk).1 (Nat.mod_lt _ (by decide))) (address_eq v _ k).1
  have mu := move (u.arg args (entries h hk).2 (inverse_lt _)) (address_eq v _ k).2
  have idx := congrArg some (dst_eq h hi hj hk)
  have word := congrArg some (regular_eq h i j hk)
  refine through (path:=.block 19 [.load (inverse (v.p k)),.load (v.p k%B)] .stop) (d.code t) ?_
  exact path%[4,mu,1,q,12,rfl,rfl,idx,word,kept% 38]

theorem store (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) (hj : j < v.digits)
    (hk : k < v.limbs) (r : Accesses P.init M R)
    (own : ∀ l, bytes 6 (v.width*v.dst i j k) v.width l → W l) :
    Through P t R W M (addressAt v L i j k) (output v i j k M) (stored v L i j k) := by
  have u := source (d.io t) r
  let after := output v i j k M
  have save (b : ℕ) (w : v.width = 2^b) (p : b = 2 ∨ b = 3) :=
    storeAt (d.io t) (h.dst hi hj hk) w p own (sp:=.sp .global) (.inr rfl) M (v.result i j k)
  rcases h.width with w|w
  · have take := congrArg some ((isFour h.fields.2.2.2).trans (decide_eq_true w))
    have put := save 2 w (.inl rfl)
    refine through (path:=.block 1 [] (.branch true (.block 5 [.load (L.outAddrs 0),.store after]
      (.branch true .stop)))) (d.code t) ?_
    exact path%[1,take,u.output,3,put,rfl,rfl,rfl,kept% 38]
  · have take := congrArg some ((isFour h.fields.2.2.2).trans (decide_eq_false (by omega)))
    have put := save 3 w (.inr rfl)
    refine through (path:=.block 1 [] (.branch false (.branch true
      (.block 5 [.load (L.outAddrs 0),.store after] .stop)))) (d.code t) ?_
    exact path%[1,take,rfl,u.output,3,put,rfl,rfl,kept% 38]

theorem more (h : Valid v) (hk : k < v.stop i) :
    plus k 1 = k+1 ∧ IntOp.taken (IntOp.ltU 64 (plus k 1) (v.stop i)) =
      decide (k+1 < v.stop i) := by
  have s := (h.range i).2.trans_lt h.fields.2.2.1
  have b := Nat.lt_of_le_of_lt hk s
  exact ⟨inc b,by rw [inc b,IntOp.lt_branch b s]⟩

theorem afterRegular (h : Valid v) (d : Device v.call P L code) (hk : k < v.stop i)
    (c : v.compact = false) (j : ℕ) :
    Through P t R W M (stored v L i j k) M (settled v L i j (k+1)) := by
  obtain ⟨inc,cmp⟩ := more h hk
  rw [settled]
  split
  · rename_i a
    rw [Input.current,ite_eq_right (by simp [c])]
    have take := congrArg some (cmp.trans (decide_eq_true a))
    refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,congrArg some inc,kept% 37]
  · rename_i a
    have take := congrArg some (cmp.trans (decide_eq_false a))
    refine through (path:=.block 2 [] (.branch false (.branch true .stop))) (d.code t) ?_
    exact path%[2,take,rfl,rfl,rfl,kept% 34]

theorem packed (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) (hj : j < v.digits)
    (hk : k < v.stop i) (c : v.compact = true) (r : Accesses P.init M R)
    (own : ∀ l, bytes 6 (v.width*v.dst i j k) v.width l → W l) :
    Through P t R W M (v.packed L i j k) (output v i j k M) (settled v L i j (k+1)) := by
  have u := source (d.io t) r
  let after := output v i j k M
  have put := storeAt (j:=3) (d.io t) (h.dst hi hj (hk.trans_le (h.range i).2)) (h.compact c)
    (.inr rfl) own (sp:=.sp .global) (.inr rfl) M (v.result i j k)
  obtain ⟨inc,cmp⟩ := more h hk
  rw [settled]
  split
  · rename_i a
    rw [Input.current,ite_eq_left c]
    have take := congrArg some (cmp.trans (decide_eq_true a))
    have word := congrArg some ((compact_eq h c i j k).symm.trans (compact_eq h c i j (k+1)))
    refine through (path:=.block 8 [.load (L.outAddrs 0),.store after] (.branch true
      .stop)) (d.code t) ?_
    exact path%[1,u.output,2,put,3,take,rfl,rfl,congrArg some inc,congrArg some (incr v i j k),
      word,kept% 37]
  · rename_i a
    have take := congrArg some (cmp.trans (decide_eq_false a))
    refine through (path:=.block 8 [.load (L.outAddrs 0),.store after] (.branch false
      .stop)) (d.code t) ?_
    exact path%[1,u.output,2,put,3,take,rfl,rfl,kept% 34]

theorem write (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) (hj : j < v.digits)
    (hk : k < v.stop i) (r : Accesses P.init M R)
    (own : ∀ l, bytes 6 (v.width*v.dst i j k) v.width l → W l) :
    Through P t R W M (v.current L i j k) (output v i j k M) (settled v L i j (k+1)) := by
  have b := hk.trans_le (h.range i).2
  cases c : v.compact
  · rw [Input.current,ite_eq_right (by simp [c])]
    exact (address h d hi hj b r).chain ((store h d hi hj b r own).chain (afterRegular h d hk c j))
  · rw [Input.current,ite_eq_left c]
    exact packed h d hi hj hk c r own

end SigabaNeo.Lattices.GPU.Runtime.Decompose

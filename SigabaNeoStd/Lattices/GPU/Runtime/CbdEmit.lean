import SigabaNeoStd.Lattices.GPU.Runtime.CbdPointer

namespace SigabaNeo.Lattices.GPU.Runtime.Cbd
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7800000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {j k n : ℕ} {c : Cursor}

/-! Expand the signed draw into the destination CRT representation. -/
def finish (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) := point 262 (v.regs L i)
def expandStart (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) :=
  point 35 ([(81,L.outAddrs 0),(60,v.word i)] ++ v.regs L i)

def fixed (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) : Bindings :=
  [(45,v.fmt.start i),(48,v.s.j i),(81,L.outAddrs 0),(60,v.word i)] ++ v.regs L i

def varying (v : Input) (L : PtxHeapLayout 0 1) (i k : ℕ) : Bindings :=
  if v.s.width = 4 then [(49,k)] ++ fixed v L i
  else [(89,k),(88,plus (L.outAddrs 0) (scaled (v.fmt.dst i k) 3)),
    (90,qPtr L.paramsAddr k),(91,muPtr v L k),(81,L.outAddrs 0),(60,v.word i)] ++ v.regs L i

def head (v : Input) (L : PtxHeapLayout 0 1) (i k : ℕ) :=
  if k < v.s.limbs then
    point (if v.s.width = 4 then 51 else 98) (varying v L i k)
  else finish v L i

def placed (v : Input) (L : PtxHeapLayout 0 1) (i k : ℕ) :=
  let a := v.fmt.residue v.word i k
  let dst := v.fmt.dst i k
  if v.s.width = 4 then
    point 82 ([(66,a),(78,dst)] ++ varying v L i k)
  else
    point 119 ([(100,a)] ++ varying v L i k)

theorem enter (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work) :
    Through P t R W M (expandStart v L i) M (head v L i 0) := by
  have nz := congrArg some ((zero64 h.shape.small.2.2.2.1).trans (decide_eq_false h.shape.limbs.ne'))
  have idx := congrArg some (Sample.Format.index_eq (p:=v.fmt) h.shape hi)
  have pos := congrArg some (Sample.Format.pos_eq (p:=v.fmt) h.shape hi)
  rw [head,ite_eq_left h.shape.limbs,varying]
  split
  · rename_i w
    have take := congrArg some ((isFour h.shape.width_lt).trans (decide_eq_true w))
    refine through (path:=.block 1 [] (.branch false (.block 10 [] (.branch true (.block 2 []
      .stop))))) (d.code t) ?_
    exact path%[1,nz,10,take,2,rfl,rfl,rfl,idx,pos,kept% 16]
  · rename_i w
    have take := congrArg some ((isFour h.shape.width_lt).trans (decide_eq_false w))
    have ptr := congrArg some (firstPtr h hi L)
    refine through (path:=.block 1 [] (.branch false (.block 10 [] (.branch false (.branch true
      (.block 9 [] .stop)))))) (d.code t) ?_
    exact path%[1,nz,10,take,rfl,9,rfl,rfl,rfl,ptr,congrArg some (qBase_eq d t),congrArg some (muBase_eq v L),kept% 16]

theorem convert (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (hk : k < v.s.limbs) (r : Accesses P.init M R) :
    Through P t R W M (head v L i k) M (placed v L i k) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have q := u.field args hk rfl
  have mu := u.mu args hk rfl
  obtain ⟨lo,lim⟩ := Sample.Format.field (p:=v.fmt) h.shape hk
  have b := word_lt v i
  have cmp := sign_eq b
  have dst := congrArg some (Sample.Format.dst_eq (p:=v.fmt) h.shape hi hk)
  rw [head,ite_eq_left hk,placed,varying]
  split
  · by_cases neg : 2^63 ≤ v.word i
    · have take := congrArg some (cmp.trans (decide_eq_true neg))
      have value := congrArg some (signed_neg b lo lim neg)
      refine through (path:=
        .block 10 [.load (v.s.modulus k%B),.load (Barrett.reciprocal (v.s.modulus k)/B)]
        (.branch true (.block 13 [] .stop))) (d.code t) ?_
      exact path%[3,q,4,mu,1,take,13,rfl,rfl,value,dst,kept% 19]
    · have take := congrArg some (cmp.trans (decide_eq_false neg))
      have value := congrArg some (signed_pos b lo lim neg)
      refine through (path:=
        .block 10 [.load (v.s.modulus k%B),.load (Barrett.reciprocal (v.s.modulus k)/B)]
        (.branch false (.block 6 [] (.branch true (.block 3 [] .stop))))) (d.code t) ?_
      exact path%[3,q,4,mu,1,take,6,rfl,3,rfl,rfl,value,dst,kept% 19]
  · have pair := move mu (muPtr_eq v L k)
    by_cases neg : 2^63 ≤ v.word i
    · have take := congrArg some (cmp.trans (decide_eq_true neg))
      have value := congrArg some (signed_neg b lo lim neg)
      refine through (path:=
        .block 3 [.load (v.s.modulus k%B),.load (Barrett.reciprocal (v.s.modulus k)/B)]
        (.branch true (.block 10 [] .stop))) (d.code t) ?_
      exact path%[q,pair,1,take,10,rfl,rfl,value,kept% 20]
    · have take := congrArg some (cmp.trans (decide_eq_false neg))
      have value := congrArg some (signed_pos b lo lim neg)
      refine through (path:=
        .block 3 [.load (v.s.modulus k%B),.load (Barrett.reciprocal (v.s.modulus k)/B)]
        (.branch false (.block 6 [] (.branch true .stop)))) (d.code t) ?_
      exact path%[q,pair,1,take,6,rfl,rfl,rfl,value,kept% 20]

theorem save (h : Valid v) (d : Device v.call P L code) (c : v.compact = false)
    (hi : i < v.fmt.work) (hk : k < v.s.limbs)
    (own : ∀ l, bytes 6 (v.call.width*v.fmt.dst i k) v.call.width l → W l) :
    Through P t R W M (placed v L i k) (v.fmt.put v.word i k M) (head v L i (k+1)) := by
  let after := v.fmt.put v.word i k M
  obtain ⟨inc,cmp⟩ := Sample.Format.advance (p:=v.fmt) h.shape hk
  rw [placed,head]
  rcases h.shape.width with w|w
  · have put := Sample.Format.store (p:=v.fmt) (j:=2) h.shape c d hi hk w (.inl rfl)
      own t M v.word
    simp only [varying,w,ite_true]
    split
    · rename_i yes
      have take := congrArg some (cmp.trans (decide_eq_true yes))
      refine through (path:=.block 5 [.store after] (.branch true .stop)) (d.code t) ?_
      exact path%[2,put,2,take,rfl,rfl,congrArg some inc,kept% 18]
    · rename_i no
      have take := congrArg some (cmp.trans (decide_eq_false no))
      refine through (path:=.block 5 [.store after] (.branch false (.branch true
        .stop))) (d.code t) ?_
      exact path%[2,put,2,take,rfl,rfl,rfl,kept% 14]
  · have put := Sample.Format.store (p:=v.fmt) (j:=3) h.shape c d hi hk w (.inr rfl)
      own t M v.word
    simp only [varying,show ¬v.s.width = 4 by omega,ite_false]
    split
    · rename_i yes
      have take := congrArg some (cmp.trans (decide_eq_true yes))
      have dst := congrArg some (ptrNext v L i k)
      have pairQ := congrArg some (qNext L.paramsAddr k)
      have pairMu := congrArg some (muNext v L k)
      refine through (path:=.block 7 [.store after] (.branch true .stop)) (d.code t) ?_
      exact path%[1,put,5,take,rfl,rfl,congrArg some inc,dst,pairQ,pairMu,kept% 16]
    · rename_i no
      have take := congrArg some (cmp.trans (decide_eq_false no))
      refine through (path:=.block 7 [.store after] (.branch false (.branch true
        .stop))) (d.code t) ?_
      exact path%[1,put,5,take,rfl,rfl,rfl,kept% 14]

theorem expand (h : Valid v) (d : Device v.call P L code) (c : v.compact = false)
    (hi : i < v.fmt.work) (r : Accesses P.init M R)
    (own : ∀ l, v.fmt.owns h.shape i l → W l) :
    ∃ N, Through P t R W M (expandStart v L i) N (finish v L i) ∧
      v.fmt.complete h.shape v.word P.init M R i N := by
  obtain ⟨N,run,out⟩ := Sample.Format.expand (p:=v.fmt) (word:=v.word) (t:=t) h.shape c hi r own
    (head v L i) (fun k hk _ access owns =>
      (convert h d hi hk access).chain (save h d c hi hk owns))
  rw [show head v L i v.fmt.s.limbs = finish v L i from ite_eq_right (Nat.lt_irrefl _)] at run
  exact ⟨N,(enter h d hi).chain run,out⟩

end SigabaNeo.Lattices.GPU.Runtime.Cbd

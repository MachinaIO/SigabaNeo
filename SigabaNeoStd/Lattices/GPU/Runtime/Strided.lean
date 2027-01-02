import SigabaNeoStd.Lattices.GPU.Runtime.StridedStart

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Strided
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8400000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Strided} {P : Machine (v.call (.strided f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.strided f)).Id} {i k j b x : ℕ}

def computed (f : Strided) (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  let rs := (289,f.acc v i k)::f.carry v L i
  if v.s.width = 4 then
    point 488 ([(407,f.term v i k),(414,polarity v i k),(328,k)] ++ rs)
  else point 609 ([(503,f.term v i k),(510,polarity v i k),(424,k)] ++ rs)

def added (f : Strided) (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  let rs := (289,f.acc v i (k+1))::f.carry v L i
  if v.s.width = 4 then point 501 ((328,k)::rs) else point 622 ((424,k)::rs)

theorem product (h : Valid v (.strided f)) (d : Device (v.call (.strided f)) P L code)
    (hi : i < v.s.count) (hk : k < v.terms) (r : Accesses P.init M R) :
    Through P t R W M (f.head v L i k) M (f.computed v L i k) := by
  have u := source (d.io t) r
  have right := u.readAt (v:=v.right (.strided f)) 1 rfl (right_lt h hi hk) (j:=3) rfl (by decide)
  have right := move right (congrArg (fun z => IntOp.ptr (L.inAddrs 1) z 3) (yIndex h hi hk))
  have val := congrArg some (prod_eq h i k)
  rcases h.shape.width with w|w
  · simp only [head,computed,ite_eq_left hk,ite_eq_left w]
    have left := u.genericAt (v:=v.left (.strided f)) 0 rfl (left_lt h hi k) (j:=2) w (by decide)
    have left := move left (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z 2) (xIndex h hi hk))
    refine through (path:=.block 102 [.load (f.xVal v i k),.load (f.yVal v i k)]
      .stop) (d.code t) ?_
    exact path%[19,left,right,81,rfl,rfl,val,kept% 30]
  · simp only [head,computed,ite_eq_left hk,ite_eq_right (show v.s.width ≠ 4 by omega)]
    have left := u.genericAt (v:=v.left (.strided f)) 0 rfl (left_lt h hi k) (j:=3) w (by decide)
    have left := move left (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z 3) (xIndex h hi hk))
    refine through (path:=.block 102 [.load (f.xVal v i k),.load (f.yVal v i k)]
      .stop) (d.code t) ?_
    exact path%[19,left,right,81,rfl,rfl,val,kept% 30]

theorem combine (h : Valid v (.strided f)) (d : Device (v.call (.strided f)) P L code)
    (hk : k < v.terms) :
    Through P t R W M (f.computed v L i k) M (f.added v L i k) := by
  have q := h.shape.q i
  have x := acc_lt h i k
  have y : f.term v i k < v.s.q i := Nat.mod_lt _ q.1
  cases sign : negative v i k
  · have take := congrArg some ((negative_eq h i hk).trans sign)
    have val := congrArg some ((addTerm x y q.2).trans
      (show _ = f.acc v i (k+1) by rw [acc,sign]))
    by_cases w : v.s.width = 4
    · simp only [computed,added,ite_eq_left w]
      refine through (path:=.branch false (.branch true (.block 6 [] .stop))) (d.code t) ?_
      exact path%[take,rfl,6,rfl,rfl,rfl,val,kept% 27]
    · simp only [computed,added,ite_eq_right w]
      refine through (path:=.branch false (.branch true (.block 6 [] .stop))) (d.code t) ?_
      exact path%[take,rfl,6,rfl,rfl,rfl,val,kept% 27]
  · have take := congrArg some ((negative_eq h i hk).trans sign)
    have val := congrArg some ((subTerm x y q.2).trans
      (show _ = f.acc v i (k+1) by rw [acc,sign]))
    by_cases w : v.s.width = 4
    · simp only [computed,added,ite_eq_left w]
      refine through (path:=.branch true (.block 4 [] (.branch true .stop))) (d.code t) ?_
      exact path%[take,4,rfl,rfl,rfl,rfl,val,kept% 27]
    · simp only [computed,added,ite_eq_right w]
      refine through (path:=.branch true (.block 4 [] (.branch true .stop))) (d.code t) ?_
      exact path%[take,4,rfl,rfl,rfl,rfl,val,kept% 27]

theorem next (h : Valid v (.strided f)) (d : Device (v.call (.strided f)) P L code)
    (hk : k < v.terms) :
    Through P t R W M (f.added v L i k) M (f.head v L i (k+1)) := by
  have cmp := advance h.limitTerms hk
  have step := congrArg some (inc (show k+1 < B from Nat.lt_of_le_of_lt hk h.limitTerms))
  rw [head]
  split
  · rename_i more
    have take := congrArg some (cmp.trans (decide_eq_true more))
    by_cases w : v.s.width = 4
    · simp only [added,ite_eq_left w]
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,step,kept% 28]
    · simp only [added,ite_eq_right w]
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,step,kept% 28]
  · rename_i more
    have take := congrArg some (cmp.trans (decide_eq_false more))
    by_cases w : v.s.width = 4
    · simp only [added,ite_eq_left w]
      refine through (path:=.block 2 [] (.branch false (.branch true .stop))) (d.code t) ?_
      exact path%[2,take,rfl,rfl,rfl,kept% 19]
    · simp only [added,ite_eq_right w]
      refine through (path:=.block 2 [] (.branch false .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 19]

theorem body (h : Valid v (.strided f)) (d : Device (v.call (.strided f)) P L code)
    (hi : i < v.s.count) (r : Accesses P.init M R)
    (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((f.cycle v L).body i) (Word.put M 6 (v.s.width*i) v.s.width (f.value v i))
      ((f.cycle v L).test (v.call (.strided f)) (plus i (v.call (.strided f)).step)) := by
  have u := source (d.io t) r
  let after := Word.put M 6 (v.s.width*i) v.s.width (f.value v i)
  have run : Through P t R W M (f.head v L i 0) M (f.head v L i v.terms) :=
    series _ (fun k hk => (product h d hi hk r).chain ((combine h d hk).chain (next h d hk)))
  refine (enter h d hi r).chain (run.chain ?_)
  rw [head,ite_eq_right (Nat.lt_irrefl _)]
  have w := isFour h.shape.width_lt
  rcases h.shape.width with width|width
  · have take := congrArg some (w.trans (decide_eq_true width))
    have put := storeAt (d.io t) hi (j:=2) width (.inl rfl) own
      (sp:=.generic) (.inl rfl) M (f.value v i)
    refine through (path:=.block 2 [.load (L.outAddrs 0)] (.branch true (.block 3 [.store after]
      (.branch true (.block 2 [] .stop))))) (d.code t) ?_
    exact path%[u.output,1,take,2,put,rfl,2,rfl,rfl,kept% 19]
  · have take := congrArg some (w.trans (decide_eq_false (by omega)))
    have put := storeAt (d.io t) hi (j:=3) width (.inr rfl) own
      (sp:=.generic) (.inl rfl) M (f.value v i)
    refine through (path:=.block 2 [.load (L.outAddrs 0)] (.branch false (.branch true
      (.block 5 [.store after] .stop)))) (d.code t) ?_
    exact path%[u.output,1,take,rfl,2,put,2,rfl,rfl,kept% 19]

theorem correct (h : Valid v (.strided f)) (fit : (v.call (.strided f)).Fits) :
    (v.call (.strided f)).Correct matrixMulArt (f.value v) :=
  launch v (.strided f) h fit (f.value v) (f.cycle v) (valid v f)
    (fun d _ _ _ _ => boot h d) (fun d _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Strided

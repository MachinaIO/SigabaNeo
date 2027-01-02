import SigabaNeoStd.Lattices.GPU.Runtime.DenseLoad

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Dense
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7100000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Dense} {P : Machine (v.call (.dense f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.dense f)).Id} {i k j b x : ℕ}

def added (f : Dense) (v : Input) (L : PtxHeapLayout 2 1) (i k j : ℕ) :=
  let rs := (548,f.partialSum v i k (j+1))::f.kept v L i k
  if v.s.width = 4 then point 855 ((601,j)::rs) else point 993 ((710,j)::rs)

theorem combine (h : Valid v (.dense f)) (d : Device (v.call (.dense f)) P L code)
    (hj : j < f.length v) :
    Through P t R W M (f.loaded v L i k j) M (f.added v L i k j) := by
  have q := h.shape.q i
  have x := partial_lt h i k j
  have y : f.term v i k j < v.s.q i := Nat.mod_lt _ q.1
  have cmp := IntOp.lt_branch ((h.shape.j i).trans h.shape.small.2.2.1)
    (hj.trans (length_lt h))
  have prod := product_eq h i k j
  rcases h.shape.width with w|w
  · simp only [loaded,added,ite_eq_left w]
    have prod := (congrArg (fun z => Wide.product (f.right v i k j) z (v.s.q i))
      (xExtend f v w i k j)).trans prod
    by_cases neg : v.s.j i < j
    · have take := congrArg some (cmp.trans (decide_eq_true neg))
      have value := (congrArg (fun z => subtract (f.partialSum v i k j) z (v.s.q i%B)) prod).trans
        (subTerm x y q.2)
      have val := congrArg some (value.trans (show _ = f.partialSum v i k (j+1) by
        rw [partialSum,inner,decide_eq_true neg]))
      refine through (path:=.block 75 [] (.branch true (.block 4 [] (.branch true
        .stop)))) (d.code t) ?_
      exact path%[75,take,4,rfl,rfl,rfl,rfl,val,kept% 32]
    · have take := congrArg some (cmp.trans (decide_eq_false neg))
      have value := (congrArg (fun z => sumWord z (f.partialSum v i k j) (v.s.q i%B)) prod).trans
        (addTerm x y q.2)
      have val := congrArg some (value.trans (show _ = f.partialSum v i k (j+1) by
        rw [partialSum,inner,decide_eq_false neg]))
      refine through (path:=.block 75 [] (.branch false (.branch true (.block 6 []
        .stop)))) (d.code t) ?_
      exact path%[75,take,rfl,6,rfl,rfl,rfl,val,kept% 32]
  · simp only [loaded,added,ite_eq_right (show v.s.width ≠ 4 by omega)]
    by_cases neg : v.s.j i < j
    · have take := congrArg some (cmp.trans (decide_eq_true neg))
      have value := (congrArg (fun z => subtract (f.partialSum v i k j) z (v.s.q i%B)) prod).trans
        (subTerm x y q.2)
      have val := congrArg some (value.trans (show _ = f.partialSum v i k (j+1) by
        rw [partialSum,inner,decide_eq_true neg]))
      refine through (path:=.block 74 [] (.branch true (.block 4 [] (.branch true
        .stop)))) (d.code t) ?_
      exact path%[74,take,4,rfl,rfl,rfl,rfl,val,kept% 32]
    · have take := congrArg some (cmp.trans (decide_eq_false neg))
      have value := (congrArg (fun z => sumWord z (f.partialSum v i k j) (v.s.q i%B)) prod).trans
        (addTerm x y q.2)
      have val := congrArg some (value.trans (show _ = f.partialSum v i k (j+1) by
        rw [partialSum,inner,decide_eq_false neg]))
      refine through (path:=.block 74 [] (.branch false (.branch true (.block 6 []
        .stop)))) (d.code t) ?_
      exact path%[74,take,rfl,6,rfl,rfl,rfl,val,kept% 32]

theorem advanceInner (h : Valid v (.dense f)) (d : Device (v.call (.dense f)) P L code)
    (hj : j < f.length v) :
    Through P t R W M (f.added v L i k j) M (f.head v L i k (j+1)) := by
  have cmp := advance (length_lt h) hj
  have step := congrArg some (inc (show j+1 < B from Nat.lt_of_le_of_lt hj (length_lt h)))
  rw [head]
  split
  · rename_i more
    have take := congrArg some (cmp.trans (decide_eq_true more))
    by_cases w : v.s.width = 4
    · simp only [added,ite_eq_left w]
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,step,kept% 33]
    · simp only [added,ite_eq_right w]
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,step,kept% 33]
  · rename_i more
    have take := congrArg some (cmp.trans (decide_eq_false more))
    by_cases w : v.s.width = 4
    · simp only [added,ite_eq_left w]
      refine through (path:=.block 2 [] (.branch false (.branch true .stop))) (d.code t) ?_
      exact path%[2,take,rfl,rfl,rfl,kept% 29]
    · simp only [added,ite_eq_right w]
      refine through (path:=.block 2 [] (.branch false .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 29]

theorem row (h : Valid v (.dense f)) (d : Device (v.call (.dense f)) P L code)
    (hi : i < v.s.count) (r : Accesses P.init M R) (hk : k < v.terms) :
    Through P t R W M (f.outer v L i k) M (f.outer v L i (k+1)) := by
  have innerStep : Through P t R W M (f.head v L i k 0) M (f.head v L i k (f.length v)) := by
    refine series _ ?_
    intro j hj
    refine Through.chain ?_ ((combine h d hj).chain (advanceInner h d hj))
    cases c : f.compact
    · exact readDense h d hi hk hj r c
    · exact readSigned h d hi hk hj r c
  refine (startRow h d hk r).chain (innerStep.chain ?_)
  have cmp := advance h.limitTerms hk
  have step := congrArg some (inc (show k+1 < B from Nat.lt_of_le_of_lt hk h.limitTerms))
  rw [head,ite_eq_right (Nat.lt_irrefl _),outer]
  split
  · rename_i more
    have take := congrArg some (cmp.trans (decide_eq_true more))
    refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,rfl,step,kept% 27]
  · rename_i more
    have take := congrArg some (cmp.trans (decide_eq_false more))
    refine through (path:=.block 2 [] (.branch false .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,kept% 21]

theorem body (h : Valid v (.dense f)) (d : Device (v.call (.dense f)) P L code)
    (hi : i < v.s.count) (r : Accesses P.init M R)
    (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((f.cycle v L).body i) (Word.put M 6 (v.s.width*i) v.s.width (f.value v i))
      ((f.cycle v L).test (v.call (.dense f)) (plus i (v.call (.dense f)).step)) := by
  have u := source (d.io t) r
  let after := Word.put M 6 (v.s.width*i) v.s.width (f.value v i)
  have run : Through P t R W M (f.outer v L i 0) M (f.outer v L i v.terms) :=
    series _ (fun _ => row h d hi r)
  refine (enter h d hi r).chain (run.chain ?_)
  rw [outer,ite_eq_right (Nat.lt_irrefl _)]
  have w := isFour h.shape.width_lt
  rcases h.shape.width with width|width
  · have take := congrArg some (w.trans (decide_eq_true width))
    have put := storeAt (d.io t) hi (j:=2) width (.inl rfl) own
      (sp:=.generic) (.inl rfl) M (f.value v i)
    refine through (path:=.block 2 [.load (L.outAddrs 0)] (.branch true (.block 3 [.store after]
      (.branch true (.block 2 [] .stop))))) (d.code t) ?_
    exact path%[u.output,1,take,2,put,rfl,2,rfl,rfl,kept% 21]
  · have take := congrArg some (w.trans (decide_eq_false (by omega)))
    have put := storeAt (d.io t) hi (j:=3) width (.inr rfl) own
      (sp:=.generic) (.inl rfl) M (f.value v i)
    refine through (path:=.block 2 [.load (L.outAddrs 0)] (.branch false (.branch true
      (.block 5 [.store after] .stop)))) (d.code t) ?_
    exact path%[u.output,1,take,rfl,2,put,2,rfl,rfl,kept% 21]

theorem correct (h : Valid v (.dense f)) (fit : (v.call (.dense f)).Fits) :
    (v.call (.dense f)).Correct matrixMulArt (f.value v) :=
  launch v (.dense f) h fit (f.value v) (f.cycle v) (valid v f)
    (fun d _ _ _ => boot h d) (fun d _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Dense

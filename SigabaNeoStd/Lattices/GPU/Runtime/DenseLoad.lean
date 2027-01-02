import SigabaNeoStd.Lattices.GPU.Runtime.DenseMath
import SigabaNeoStd.Lattices.GPU.Runtime.DenseStart

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Dense
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7800000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Dense} {P : Machine (v.call (.dense f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.dense f)).Id} {i k j b x : ℕ}

/-! An outer step fixes the row and column. The inner loop is indexed
by all coefficients for convolution, and has one iteration for evaluation. -/

def kept (f : Dense) (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  [(594,L.inAddrs 0),(597,leftBase v i k),(599,rightBase v i k),
   (600,low (colWord v i k) v.s.degree)] ++ f.outerRegs v L i k

def cursor (f : Dense) (v : Input) (L : PtxHeapLayout 2 1) (i k j r : ℕ) :=
  [(r,j),(548,f.partialSum v i k j)] ++ f.kept v L i k

def head (f : Dense) (v : Input) (L : PtxHeapLayout 2 1) (i k j : ℕ) :=
  if j < f.length v then
    if v.s.width = 4 then point 721 (f.cursor v L i k j 601)
    else point 860 (f.cursor v L i k j 710)
  else point 996 ((548,f.partialSum v i k j)::f.outerRegs v L i k)

def loaded (f : Dense) (v : Input) (L : PtxHeapLayout 2 1) (i k j : ℕ) :=
  let flag := IntOp.ltU 64 (v.s.j i) j
  if v.s.width = 4 then
    point 767 ([(628,f.right v i k j),(610,f.left v i k j),(603,flag)] ++ f.cursor v L i k j 601)
  else point 906 ([(737,f.right v i k j),(719,f.left v i k j),(712,flag)] ++ f.cursor v L i k j 710)

theorem startRow (h : Valid v (.dense f)) (d : Device (v.call (.dense f)) P L code)
    (hk : k < v.terms) (r : Accesses P.init M R) :
    Through P t R W M (f.outer v L i k) M (f.head v L i k 0) := by
  have u := source (d.io t) r
  have len := congrArg some ((zero64 (length_lt h)).trans (decide_eq_false (length_pos h).ne'))
  have w := isFour h.shape.width_lt
  simp only [outer,ite_eq_left hk,head,ite_eq_left (length_pos h)]
  split
  · rename_i width
    have take := congrArg some (w.trans (decide_eq_true width))
    refine through (path:=.block 1 [] (.branch false (.block 10 [.load (L.inAddrs 0)]
      (.branch true (.block 1 [] .stop))))) (d.code t) ?_
    exact path%[1,len,3,u.input 0,6,take,1,rfl,rfl,kept% 34]
  · rename_i width
    have take := congrArg some (w.trans (decide_eq_false width))
    refine through (path:=.block 1 [] (.branch false (.block 10 [.load (L.inAddrs 0)]
      (.branch false (.branch true (.block 1 [] .stop)))))) (d.code t) ?_
    exact path%[1,len,3,u.input 0,6,take,rfl,1,rfl,rfl,kept% 34]

theorem readDense (h : Valid v (.dense f)) (d : Device (v.call (.dense f)) P L code)
    (hi : i < v.s.count) (hk : k < v.terms) (hj : j < f.length v) (r : Accesses P.init M R)
    (c : f.compact = false) :
    Through P t R W M (f.head v L i k j) M (f.loaded v L i k j) := by
  have u := source (d.io t) r
  have take := congrArg some ((flag f.compact).trans (decide_eq_true c))
  have y := rhsFull h hk hj (by simp [c]) i
  have val : f.raw v i k j = f.right v i k j := by simp [right,c]
  have w : (v.right (.dense f)).width = v.s.width := by simp [Input.right,c]
  rcases h.shape.width with width|width
  · have x := u.genericAt (v:=v.left (.dense f)) 0 rfl (lhs_lt h hi hk hj)
      (j:=2) width (by decide)
    have x := move x (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z 2) (xAddr h hi hk hj))
    have yRead := u.readAt (v:=v.right (.dense f)) 1 rfl (rhs_lt h i hk hj) (j:=2)
      (w.trans width) (by decide)
    have yRead := equals (move yRead (congrArg (fun z => IntOp.ptr (L.inAddrs 1) z 2) y)) val
    simp only [head,loaded,ite_eq_left hj,ite_eq_left width]
    refine through (path:=.block 11 [.load (f.left v i k j)] (.branch true
      (.block 5 [.load (L.inAddrs 1),.load (f.right v i k j)] (.branch true .stop)))) (d.code t) ?_
    exact path%[8,x,2,take,u.input 1,3,yRead,rfl,rfl,rfl,kept% 37]
  · have x := u.genericAt (v:=v.left (.dense f)) 0 rfl (lhs_lt h hi hk hj)
      (j:=3) width (by decide)
    have x := move x (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z 3) (xAddr h hi hk hj))
    have yRead := u.readAt (v:=v.right (.dense f)) 1 rfl (rhs_lt h i hk hj) (j:=3)
      (w.trans width) (by decide)
    have yRead := equals (move yRead (congrArg (fun z => IntOp.ptr (L.inAddrs 1) z 3) y)) val
    simp only [head,loaded,ite_eq_left hj,ite_eq_right (show v.s.width ≠ 4 by omega)]
    refine through (path:=.block 11 [.load (f.left v i k j)] (.branch true
      (.block 5 [.load (L.inAddrs 1),.load (f.right v i k j)] (.branch true .stop)))) (d.code t) ?_
    exact path%[8,x,2,take,u.input 1,3,yRead,rfl,rfl,rfl,kept% 37]

theorem readSigned (h : Valid v (.dense f)) (d : Device (v.call (.dense f)) P L code)
    (hi : i < v.s.count) (hk : k < v.terms) (hj : j < f.length v) (r : Accesses P.init M R)
    (c : f.compact = true) :
    Through P t R W M (f.head v L i k j) M (f.loaded v L i k j) := by
  have u := source (d.io t) r
  have cmp := congrArg some ((flag f.compact).trans (decide_eq_false (by simp [c])))
  have args : (v.call (.dense f)).params = v.s.params (v.args (.dense f)) := rfl
  have perLimb := u.viaTail (j:=3) args rfl (bool_lt f.perLimb)
  rw [← tail_eq v L] at perLimb
  have y := u.readAt (v:=v.right (.dense f)) 1 rfl (rhs_lt h i hk hj) (j:=3)
    (yWidth f v c) (by decide)
  have y := move y (congrArg (fun z => IntOp.ptr (L.inAddrs 1) z 3) (yAddr h hk hj c i))
  have eq : signed (f.raw v i k j) (v.s.q i) = f.right v i k j := by simp [right,c]
  have q := h.shape.q i
  have b := raw_lt h i k j
  rcases h.shape.width with width|width
  · have x := u.genericAt (v:=v.left (.dense f)) 0 rfl (lhs_lt h hi hk hj)
      (j:=2) width (by decide)
    have x := move x (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z 2) (xAddr h hi hk hj))
    simp only [head,loaded,ite_eq_left hj,ite_eq_left width]
    by_cases neg : 2^63 ≤ f.raw v i k j
    · have take := congrArg some ((sign_eq b).trans (decide_eq_true neg))
      have val := congrArg some ((signed_neg b q.1 q.2 neg).trans eq)
      refine through (path:=.block 11 [.load (f.left v i k j)] (.branch false
        (.block 10 [.load f.perLimb.toNat,.load (L.inAddrs 1),.load (f.raw v i k j)] (.branch true
        (.block 10 [] .stop))))) (d.code t) ?_
      exact path%[8,x,2,cmp,perLimb,3,u.input 1,3,y,1,take,10,rfl,rfl,val,kept% 36]
    · have take := congrArg some ((sign_eq b).trans (decide_eq_false neg))
      have val := congrArg some ((signed_pos b q.1 q.2 neg).trans eq)
      refine through (path:=.block 11 [.load (f.left v i k j)] (.branch false
        (.block 10 [.load f.perLimb.toNat,.load (L.inAddrs 1),.load (f.raw v i k j)]
        (.branch false (.block 6 [] (.branch true .stop)))))) (d.code t) ?_
      exact path%[8,x,2,cmp,perLimb,3,u.input 1,3,y,1,take,6,rfl,rfl,rfl,val,kept% 36]
  · have x := u.genericAt (v:=v.left (.dense f)) 0 rfl (lhs_lt h hi hk hj)
      (j:=3) width (by decide)
    have x := move x (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z 3) (xAddr h hi hk hj))
    simp only [head,loaded,ite_eq_left hj,ite_eq_right (show v.s.width ≠ 4 by omega)]
    by_cases neg : 2^63 ≤ f.raw v i k j
    · have take := congrArg some ((sign_eq b).trans (decide_eq_true neg))
      have val := congrArg some ((signed_neg b q.1 q.2 neg).trans eq)
      refine through (path:=.block 11 [.load (f.left v i k j)] (.branch false
        (.block 10 [.load f.perLimb.toNat,.load (L.inAddrs 1),.load (f.raw v i k j)] (.branch true
        (.block 10 [] .stop))))) (d.code t) ?_
      exact path%[8,x,2,cmp,perLimb,3,u.input 1,3,y,1,take,10,rfl,rfl,val,kept% 36]
    · have take := congrArg some ((sign_eq b).trans (decide_eq_false neg))
      have val := congrArg some ((signed_pos b q.1 q.2 neg).trans eq)
      refine through (path:=.block 11 [.load (f.left v i k j)] (.branch false
        (.block 10 [.load f.perLimb.toNat,.load (L.inAddrs 1),.load (f.raw v i k j)]
        (.branch false (.block 6 [] (.branch true .stop)))))) (d.code t) ?_
      exact path%[8,x,2,cmp,perLimb,3,u.input 1,3,y,1,take,6,rfl,rfl,rfl,val,kept% 36]

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Dense

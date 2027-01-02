import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttStart

/-! # The five Shoup multiplications in the strided transform -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 6800000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


namespace Frame

variable (b : Plan) (d : Job) (t : b.Lanes)

def forwardCopyIn (i a x sh : ℕ) :=
  point 84 ((62,a)::(65,x)::(67,sh)::(68,top d.p)::
    (57,i)::(50,narrow d.p)::copying b d t)

def forwardCopyOut (i z : ℕ) :=
  point 133 ((83,z)::(57,i)::(50,narrow d.p)::copying b d t)

def inversePairIn (r i l u v a x sh : ℕ) :=
  point 193 ((139,a)::(143,x)::(145,sh)::(146,top d.p)::
    (132,l)::(133,test b.w)::(134,v)::(138,u)::(126,i)::common b d t r)

def inversePairOut (r i l u v z : ℕ) :=
  point 242 ((161,z)::(132,l)::(133,test b.w)::(134,v)::(138,u)::(126,i)::common b d t r)

def forwardPairIn (r i u a x sh : ℕ) :=
  point 310 ((213,a)::(224,x)::(226,sh)::(220,top d.p)::
    (203,test b.w)::(208,u)::(196,i)::common b d t r)

def forwardPairOut (r i u z : ℕ) :=
  point 359 ((241,z)::(203,test b.w)::(208,u)::(196,i)::common b d t r)

def divideLengthIn (i o a x sh : ℕ) :=
  point 394 ((276,a)::(279,x)::(282,sh)::
    (272,i)::(274,o)::(275,test b.w)::(283,top d.p)::scaling b d t)

def divideLengthOut (i o z : ℕ) :=
  point 443 ((298,z)::(272,i)::(274,o)::(275,test b.w)::(283,top d.p)::scaling b d t)

def inverseCopyIn (i o a x sh : ℕ) :=
  point 448 ((298,a)::(324,x)::(326,sh)::(283,top d.p)::
    (272,i)::(274,o)::(275,test b.w)::scaling b d t)

def inverseCopyOut (i o z : ℕ) :=
  point 497 ((341,z)::(272,i)::(274,o)::(275,test b.w)::scaling b d t)

end Frame

/-- Each expanded multiply has the same three branches, with different
register numbers. Check the branch tests and all instructions at every site. -/
local macro "twiddle_path" p:ident a:ident x:ident h1:ident h2:ident h3:ident h4:ident cnt:num : tactic =>
  `(tactic| (
    by_cases big : 2^63 ≤ $p
    · have g := (top_eq $h1).trans (decide_eq_true big)
      refine through (C:=transform_kernel.body)
        (path:=.branch true (.block 22 [] (.branch true .stop))) rfl ?_
      exact path%[congrArg some g,22,rfl,rfl,rfl,congrArg some (full_times $h1 $h2 $h3 $h4 big),kept% $cnt]
    · have g := (top_eq $h1).trans (decide_eq_false big)
      by_cases small : $p < 2^31 ∧ $a < 2^32
      · have f := (use32_eq $h1 $h2).trans (decide_eq_true small)
        refine through (C:=transform_kernel.body) (path:=.branch false
          (.block 3 [] (.branch true (.block 12 [] (.branch true .stop))))) rfl ?_
        exact path%[congrArg some g,3,congrArg some f,12,rfl,rfl,rfl,
          congrArg some (fast_times $h1 $h3 $h4 small),kept% $cnt]
      · have f := (use32_eq $h1 $h2).trans (decide_eq_false small)
        refine through (C:=transform_kernel.body) (path:=.branch false
          (.block 3 [] (.branch false (.branch true (.block 7 [] .stop))))) rfl ?_
        exact path%[congrArg some g,3,congrArg some f,rfl,7,rfl,rfl,
          congrArg some (single_times $h1 $h2 $h4 $x big small),kept% $cnt]))

variable {a x sh : ℕ} (hp : d.p < 2^64) (ha : a < 2^64) (hx : x < 2^64) (hs : sh < 2^64)
include hp ha hx hs

theorem forwardCopy (heap : List Alloc) (t : b.Lanes) (i : ℕ) :
    Through (b.prog heap) t R blank M (Frame.forwardCopyIn b d t i a x sh) M
      (Frame.forwardCopyOut b d t i (times d.p a x sh)) := by
  twiddle_path d.p a x hp ha hx hs 19

theorem inversePair (heap : List Alloc) (t : b.Lanes) (r i l u v : ℕ) :
    Through (b.prog heap) t R blank M (Frame.inversePairIn b d t r i l u v a x sh) M
      (Frame.inversePairOut b d t r i l u v (times d.p a x sh)) := by
  twiddle_path d.p a x hp ha hx hs 26

theorem forwardPair (heap : List Alloc) (t : b.Lanes) (r i u : ℕ) :
    Through (b.prog heap) t R blank M (Frame.forwardPairIn b d t r i u a x sh) M
      (Frame.forwardPairOut b d t r i u (times d.p a x sh)) := by
  twiddle_path d.p a x hp ha hx hs 24

theorem divideLength (heap : List Alloc) (t : b.Lanes) (i o : ℕ) :
    Through (b.prog heap) t R blank M (Frame.divideLengthIn b d t i o a x sh) M
      (Frame.divideLengthOut b d t i o (times d.p a x sh)) := by
  twiddle_path d.p a x hp ha hx hs 14

theorem inverseCopy (heap : List Alloc) (t : b.Lanes) (i o : ℕ) :
    Through (b.prog heap) t R blank M (Frame.inverseCopyIn b d t i o a x sh) M
      (Frame.inverseCopyOut b d t i o (times d.p a x sh)) := by
  twiddle_path d.p a x hp ha hx hs 13

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

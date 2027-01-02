import SigabaNeoStd.Lattices.GPU.Runtime.StridedMath
import SigabaNeoStd.Lattices.GPU.Runtime.MatrixStart

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Strided
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6400000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Strided} {P : Machine (v.call (.strided f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.strided f)).Id} {i k j b x : ℕ}

theorem valid (v : Input) (f : Strided) (L : PtxHeapLayout 2 1) :
    (f.cycle v L).Valid (v.call (.strided f)) code := ⟨rfl,rfl,.inr rfl,fun _ => kept% 18⟩

theorem boot (h : Valid v (.strided f)) (d : Device (v.call (.strided f)) P L code) :
    Through P t R W P.init (v.selected L (.strided f) t) P.init
      ((f.cycle v L).head (v.call (.strided f)) ((v.call (.strided f)).index t)) := by
  have cmp := Regs.guard (p:=v.call (.strided f)) t h.size h.limit
  have ix := congrArg some (Regs.index t)
  have ct := congrArg some h.size
  have step := congrArg some (Regs.step (v.call (.strided f)))
  rw [Cycle.head]
  split
  · rename_i active
    have take := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    refine through (path:=.block 10 [] (.branch false (.block 4 [] .stop))) (d.code t) ?_
    exact path%[10,take,4,rfl,rfl,ix,ct,step,kept% 15]
  · rename_i idle
    have take := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    refine through (path:=.block 10 [] (.branch true .stop)) (d.code t) ?_
    exact path%[10,take,rfl,rfl,True.intro]

def carry (f : Strided) (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  [(325,f.leftBase v i),(315,f.rightBase v i),(290,v.s.j i),
   (320,plus (v.s.j i) v.s.degree),(302,v.s.q i%B),(308,(Wide.mu (v.s.q i)).1),
   (318,(Wide.mu (v.s.q i)).2),(319,L.inAddrs 0),(327,L.inAddrs 1)] ++ f.regs v L i

def done (f : Strided) (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  point 625 ((289,f.acc v i k)::f.regs v L i)

def head (f : Strided) (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  if k < v.terms then
    if v.s.width = 4 then point 386 ([(328,k),(289,f.acc v i k)] ++ f.carry v L i)
    else point 507 ([(424,k),(289,f.acc v i k)] ++ f.carry v L i)
  else f.done v L i k

theorem enter (h : Valid v (.strided f)) (d : Device (v.call (.strided f)) P L code)
    (hi : i < v.s.count) (r : Accesses P.init M R) :
    Through P t R W M ((f.cycle v L).body i) M (f.head v L i 0) := by
  have u := source (d.io t) r
  have args : (v.call (.strided f)).params = v.s.params (v.args (.strided f)) := rfl
  have b := h.small hi
  have q := u.modulus args h.shape b
  have pair := u.pair args (h.shape.limb i) (Regs.limb h.shape b)
  have high := move pair.2 (pairHigh _)
  obtain ⟨xm,ym,cm⟩ := h.strides f rfl
  have sx := u.viaTail (j:=2) args rfl xm
  have sy := u.viaTail (j:=3) args rfl ym
  have sc := u.viaTail (j:=4) args rfl cm
  rw [← tail_eq v L] at sx sy sc
  have take := congrArg some ((zero64 h.limitTerms).trans (decide_eq_false h.terms.ne'))
  have w := isFour h.shape.width_lt
  have j := mod_eq b h.shape.degree h.shape.small.2.2.1
  have n := congrArg some (congrArg (fun z => plus z v.s.degree) j)
  have lx := congrArg some (lbase_eq h hi)
  have ry := congrArg some (rbase_eq h hi)
  simp only [head,ite_eq_left h.terms]
  split
  · rename_i width
    have branch := congrArg some (w.trans (decide_eq_true width))
    refine through (path:=
      .block 39 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).1),.load f.matrix,
        .load f.row,.load f.coeff]
      (.branch false
      (.block 11 [.load ((Wide.mu (v.s.q i)).2),.load (L.inAddrs 0),.load (L.inAddrs 1)]
      (.branch true (.block 2 [] .stop))))) (d.code t) ?_
    exact path%[24,q,5,pair.1,sx,1,sy,1,sc,3,take,1,high,u.input 0,6,u.input 1,1,branch,2,rfl,rfl,
      rfl,rfl,lx,ry,congrArg some j,n,kept% 23]
  · rename_i width
    have branch := congrArg some (w.trans (decide_eq_false width))
    refine through (path:=
      .block 39 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).1),.load f.matrix,
        .load f.row,.load f.coeff]
      (.branch false
      (.block 11 [.load ((Wide.mu (v.s.q i)).2),.load (L.inAddrs 0),.load (L.inAddrs 1)]
      (.branch false (.branch true (.block 2 [] .stop)))))) (d.code t) ?_
    exact path%[24,q,5,pair.1,sx,1,sy,1,sc,3,take,1,high,u.input 0,6,u.input 1,1,branch,rfl,2,rfl,
      rfl,rfl,rfl,lx,ry,congrArg some j,n,kept% 23]

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Strided

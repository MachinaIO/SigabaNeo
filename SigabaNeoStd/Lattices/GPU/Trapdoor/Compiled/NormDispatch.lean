import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormFlow

/-! # Calculating both plane addresses and selecting the recovery branch -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def saved (s : Shape) (key c k j : ℕ) (x : ℤ) : Bindings :=
  (53,key+s.gram 1+4*pos s c k j)::(18,step k j)::partials key c k x

def dualParams (s : Shape) (key c k j : ℕ) : Bindings :=
  [(25,extend s.n),(35,extend s.dim),(36,s.count),(23,extend s.width),
    (49,key+s.row),(52,4*pos s c k j)]

def choice (s : Shape) (key c k j : ℕ) (x : ℤ) :=
  point 50 ((43,s.sampling.radius)::(dualParams s key c k j ++ saved s key c k j x))

def chosen (s : Shape) (key c k j : ℕ) (x : ℤ) :=
  if s.wideGram then point 81 ((58,extend s.m)::(dualParams s key c k j ++ saved s key c k j x))
  else point 75 (saved s key c k j x)

variable {s : Shape} {key c k j i : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ}

theorem offset (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (arg : Args s key ((prog s key heap).env t) (prog s key heap).init)
    (hj : j < visits s t.2) (es : List Word.Edit) (x : ℤ) :
    let P := prog s key heap
    let M := Word.patch P.init es
    Through P t (localRead s t) (writes s t) M (rowHead key t.1 t.2 j x) M
      (choice s key t.1 t.2 j x) := by
  have hp := inside t.1 ((active t.2.isLt).mp hj)
  have eq := col_eq h hp
  have bytesEq : (col s t.1 (step t.2 j) <<< 2)%2^64 = 4*pos s t.1 t.2 j := by
    rw [eq,Nat.shiftLeft_eq,Nat.mul_comm]; exact Nat.mod_eq_of_lt (pos_lt h hp)
  have ptrEq : secondAddr s key (col s t.1 (step t.2 j)) = key+s.gram 1+4*pos s t.1 t.2 j := by
    rw [eq,secondAddr_eq h placed buf hp]
  refine through (C:=norm_kernel.body)
    (path:=.block 32 [.vector [s.count,s.digits],.vector [s.width,s.dim],.load s.n,
      .load s.count,.load s.width,.vector [s.m,s.sampling.radius]] .stop) rfl ?_
  exact path%[rfl,Word.vector_param arg.digits allow es,rfl,Word.vector_param arg.dims allow es,
    1,Word.load_param arg.n allow es,11,Word.load_param arg.count allow es,3,
    Word.load_param arg.width allow es,1,rfl,Word.vector_param arg.secret allow es,10,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (rowBase_eq h placed buf),congrArg some bytesEq,
    congrArg some ptrEq,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem dispatch (h : s.Valid)
    (arg : Args s key ((prog s key heap).env t) (prog s key heap).init)
    (j : ℕ) (es : List Word.Edit) (x : ℤ) :
    let P := prog s key heap
    let M := Word.patch P.init es
    Through P t (localRead s t) (writes s t) M (choice s key t.1 t.2 j x) M
      (chosen s key t.1 t.2 j x) := by
  have small := (WideOp.tests h).1
  unfold chosen
  cases e : s.wideGram
  · rw [e] at small
    refine through (C:=norm_kernel.body)
      (path:=.block 23 [.load s.m] (.branch true .stop)) rfl ?_
    exact path%[3,Word.load_param arg.m allow es,19,congrArg some small,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · rw [e] at small
    refine through (C:=norm_kernel.body)
      (path:=.block 23 [.load s.m] (.branch false (.branch true .stop))) rfl ?_
    exact path%[3,Word.load_param arg.m allow es,19,congrArg some small,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

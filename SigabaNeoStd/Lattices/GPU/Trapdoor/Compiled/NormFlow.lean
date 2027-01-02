import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormMemory

/-! # Entering the strided Gram scan, including lanes with no input -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def partials (key c k : ℕ) (x : ℤ) : Bindings :=
  [(8,lo x),(13,hi x),(6,k),(4,key),(7,262160),(17,256),(15,c)]

def rowHead (key c k j : ℕ) (x : ℤ) :=
  point 18 ((18,step k j)::partials key c k x)

def treeHead (key k : ℕ) (x : ℤ) :=
  point 162 [(8,lo x),(13,hi x),(6,k),(4,key),(7,262160)]

def next (s : Shape) (key c k j : ℕ) (x : ℤ) :=
  if j < visits s k then rowHead key c k j x else treeHead key k x

def increment (key c k j : ℕ) (x : ℤ) :=
  point 156 ((18,step k j)::partials key c k x)

variable {s : Shape} {key j i : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ}

theorem enter (h : s.Valid)
    (arg : Args s key ((prog s key heap).env t) (prog s key heap).init) :
    let P := prog s key heap
    Through P t (localRead s t) (writes s t) P.init (P.env t).start P.init
      (next s key t.1 t.2 0 0) := by
  have hk := t.2.isLt
  have hc := row_lt t.1
  have lane : extend (t.2.val%256) = t.2.val := by
    rw [Nat.mod_eq_of_lt hk,extend_eq (by omega)]
  have row : extend (t.1.val%s.width) = t.1.val := by
    rw [Nat.mod_eq_of_lt hc,extend_eq (by have := h.width_le; omega)]
  have test : taken (bit (Cmp.le.on 64 false (wide s.n s.width) (extend (t.2.val%256)))) =
      decide (s.cells ≤ t.2.val) := by
    simp only [extent_eq h,lane,taken_bit,Cmp.on,Bool.false_eq_true,ite_false,
      Cmp.test,Nat.mod_eq_of_lt (by have := h.cells_range; omega : s.cells < 2^64),
      Nat.mod_eq_of_lt (by omega : t.2.val < 2^64),Int.ofNat_le]
  unfold next
  split
  · rename_i yes
    have e := (active hk).mp yes
    simp only [step,Nat.zero_mul,Nat.add_zero] at e
    refine through (C:=norm_kernel.body)
      (path:=.block 11 [.load key,.load s.width,.load s.n] (.branch false (.block 6 [] .stop)))
      rfl ?_
    exact path%[1,Word.load_param arg.key allow [],4,Word.load_param arg.width allow [],
      Word.load_param arg.n allow [],3,congrArg some (test.trans (decide_eq_false (not_le.mpr e))),6,
      rfl,rfl,congrArg some lane,rfl,rfl,congrArg some lane,rfl,rfl,rfl,congrArg some row,True.intro]
  · rename_i no
    have e := mt (active hk).mpr no
    simp only [step,Nat.zero_mul,Nat.add_zero] at e
    refine through (C:=norm_kernel.body)
      (path:=.block 11 [.load key,.load s.width,.load s.n] (.branch true .stop)) rfl ?_
    exact path%[1,Word.load_param arg.key allow [],4,Word.load_param arg.width allow [],
      Word.load_param arg.n allow [],3,congrArg some (test.trans (decide_eq_true (le_of_not_gt e))),
      rfl,rfl,rfl,rfl,congrArg some lane,rfl,rfl,True.intro]

theorem bump (h : s.Valid) (hj : j < visits s t.2)
    (arg : Args s key ((prog s key heap).env t) (prog s key heap).init)
    (x : ℤ) (es : List Word.Edit) :
    let P := prog s key heap
    let M := Word.patch P.init es
    Through P t (localRead s t) (writes s t) M (increment key t.1 t.2 j x) M
      (next s key t.1 t.2 (j+1) x) := by
  have lim := (active t.2.isLt).mp hj
  have := h.cells_range
  have adv : (step t.2 j+256)%2^64 = step t.2 (j+1) := by unfold step at *; omega
  have test : taken (bit (Cmp.lt.on 64 false ((step t.2 j+256)%2^64) (wide s.n s.width))) =
      decide (j+1 < visits s t.2) := by
    simp only [extent_eq h,adv,taken_bit,WideOp.less64
      (by unfold step at *; unfold DoubleWord.base; omega : step t.2 (j+1) < DoubleWord.base)
      (by unfold DoubleWord.base; omega : s.cells < DoubleWord.base),active t.2.isLt]
  unfold next
  split
  · rename_i yes
    refine through (C:=norm_kernel.body)
      (path:=.block 5 [.load s.width,.load s.n] (.branch true .stop)) rfl ?_
    exact path%[1,Word.load_param arg.width allow es,Word.load_param arg.n allow es,2,
      congrArg some (test.trans (decide_eq_true yes)),rfl,rfl,congrArg some adv,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · rename_i no
    refine through (C:=norm_kernel.body)
      (path:=.block 5 [.load s.width,.load s.n] (.branch false .stop)) rfl ?_
    exact path%[1,Word.load_param arg.width allow es,Word.load_param arg.n allow es,2,
      congrArg some (test.trans (decide_eq_false no)),rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SumWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotArguments

/-! # Computing a coefficient and a plane for the block product -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape} {src dst : ℕ} {heap : List Alloc} {t : Lanes s}

def liveInputs (s : Shape) (src dst c k : ℕ) : Bindings :=
  [(3,layer s c),(5,src),(6,dst),(8,tile s c),(11,k),(13,cell s c k),
   (14,262160),(17,s.n),(18,s.cells),(20,active s c k)]

def projected (s : Shape) (src dst c k : ℕ) :=
  let i := active s c k
  point 31 ((23,i/s.n)::(25,i%s.n)::liveInputs s src dst c k)

def selected (s : Shape) (src dst c k : ℕ) :=
  point 41 [(5,src),(6,dst),(8,tile s c),(11,k),(14,262160),(17,s.n),
    (20,cell s c k),(32,layer s c),(36,atIndex s (cell s c k) (layer s c))]

def data (s : Shape) (dst c k : ℕ) (z : ℤ) :=
  point 67 [(38,lo z),(39,hi z),(11,k),(6,dst),(8,tile s c),(14,262160),(32,layer s c)]

def posCode (s : Shape) (c k : ℕ) :=
  (IntOp.wide (tile s c) 256+extend (k%256))%2^64

theorem pos_eq (h : s.Valid) (t : Lanes s) :
    posCode s t.1 t.2 = cell s t.1 t.2 := by
  have := tile_lt h t.1
  have := h.tiles_range
  rw [posCode,Nat.mod_eq_of_lt t.2.isLt,wide_eq (by omega) (by decide),extend_eq (by omega)]
  exact Nat.mod_eq_of_lt (cell_lt h t)

theorem select_eq (h : s.Valid) (t : Lanes s) :
    let p := posCode s t.1 t.2
    let test := bit (Cmp.lt.on 64 false p (IntOp.wide s.n s.width))
    (if test = 0 then 0 else p) = active s t.1 t.2 := by
  simp only [pos_eq h,extent_eq h,bit,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    decide_eq_true_eq,Nat.mod_eq_of_lt (cell_lt h t),
    Nat.mod_eq_of_lt (show s.cells < 2^64 by have := h.cells_range; omega),Int.ofNat_lt,active]
  by_cases inside : cell s t.1 t.2 < s.cells <;> simp [inside]

theorem project (h : s.Valid) (a : Args s src dst ((prog s src dst heap).env t)
    (prog s src dst heap).init) :
    let P := prog s src dst heap
    Through P t (input s) blank P.init (P.env t).start P.init
      (projected s src dst t.1 t.2) := by
  let P := prog s src dst heap
  let i := active s t.1 t.2
  have lt : i < 2^64 := by
    have := cell_lt h t
    unfold i active
    split <;> omega
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have par : ∀ l, Word.Param l → input s l := fun _ => Or.inl
  have front : Through P t (input s) blank P.init (P.env t).start P.init
      (point 17 (liveInputs s src dst t.1 t.2)) := by
    refine through (C:=dot_kernel.body)
      (path:=.block 17 [.load src,.load dst,.load s.width,.load s.n] .stop) rfl ?_
    exact path%[1,Word.load_param a.src par [],Word.load_param a.dst par [],8,
      Word.load_param a.width par [],Word.load_param a.n par [],4,rfl,rfl,rfl,rfl,rfl,
      congrArg some (extend_eq (show tile s t.1 < 2^32 by have := tile_lt h t.1; have := h.tiles_range; omega)),
      congrArg some (Nat.mod_eq_of_lt t.2.isLt),congrArg some (pos_eq h t),rfl,
      congrArg some (extend_eq hn),congrArg some (extent_eq h),congrArg some (select_eq h t),
      True.intro]
  refine front.chain ?_
  by_cases short : i < 2^32
  · have g := (highWord_test lt).trans (decide_eq_true short)
    have e := Lift.split_narrow h short
    have d : Exact (.div 32 false) 2 [IntOp.narrow i,IntOp.narrow s.n] := by
      rw [narrow_eq hn]; exact exact_div 32 _ h.n_pos hn
    rw [extend_eq hn] at e
    refine through (C:=dot_kernel.body) (path:=.block 2 [] (.branch true (.block 7 [] .stop))) rfl ?_
    exact path%[2,congrArg some g,2,d,4,rfl,rfl,congrArg some e.1,congrArg some e.2,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · have g := (highWord_test lt).trans (decide_eq_false short)
    have e := Lift.split_wide h lt
    rw [extend_eq hn] at e
    refine through (C:=dot_kernel.body)
      (path:=.block 2 [] (.branch false (.block 3 [] (.branch true .stop)))) rfl ?_
    exact path%[2,congrArg some g,exact_div 64 _ h.n_pos (by omega),2,rfl,
      rfl,rfl,congrArg some e.1,congrArg some e.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem select (h : s.Valid) (src dst : ℕ) (heap : List Alloc) (t : Lanes s) :
    let P := prog s src dst heap
    Through P t (input s) blank P.init (projected s src dst t.1 t.2) P.init
      (if cell s t.1 t.2 < s.cells then selected s src dst t.1 t.2 else data s dst t.1 t.2 0) := by
  have guard := ge (cell_lt h t) (show s.cells < 2^64 by have := h.cells_range; omega)
  have layerEq := extend_eq (show layer s t.1 < 2^32 from
    (layer_lt s t.1).trans (by decide))
  by_cases inside : cell s t.1 t.2 < s.cells
  · rw [ite_eq_left inside]
    have g := guard.trans (decide_eq_false (not_le.mpr inside))
    have act : active s t.1 t.2 = cell s t.1 t.2 := ite_eq_left inside
    have e : codeIndex s.n (active s t.1 t.2/s.n) (active s t.1 t.2%s.n) (layer s t.1) =
        atIndex s (cell s t.1 t.2) (layer s t.1) := by
      rw [active,ite_eq_left inside,codeIndex_eq h inside (layer_lt ..)]
    refine through (C:=dot_kernel.body) (path:=.block 9 [] (.branch false .stop)) rfl ?_
    exact path%[9,congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some act,
      congrArg some layerEq,congrArg some e,True.intro]
  · rw [ite_eq_right inside]
    have g := guard.trans (decide_eq_true (not_lt.mp inside))
    refine through (C:=dot_kernel.body) (path:=.block 9 [] (.branch true .stop)) rfl ?_
    exact path%[9,congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some layerEq,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot

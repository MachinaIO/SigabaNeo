import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVIndex

/-! # Selecting the active coefficient and computing the two read addresses -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def saved (s : Shape) (src c k : ℕ) : Bindings :=
  [(7,c),(10,k),(2,k),(4,src),(12,index c k),(17,s.cells),(19,active s c k),(13,262148)]

def atTest (s : Shape) (src dst c k : ℕ) :=
  let i := active s c k
  point 20 ((22,bit (Cmp.eq.on 64 true (highWord i) 0))::(16,extend s.n)::
    (20,s.components)::(5,dst)::saved s src c k)

def atRem (s : Shape) (src dst c k : ℕ) :=
  point 27 ((23,active s c k%s.n)::(16,extend s.n)::(20,s.components)::(5,dst)::
    saved s src c k)

def dual (s : Shape) (dst c k : ℕ) : Bindings :=
  [(30,cell s (active s c k) 0),(16,extend s.n),(35,dst+s.right 0),(39,dst+s.right 1)]

def atRead (s : Shape) (src dst c k : ℕ) :=
  let d := 4*cell s (active s c k) 0
  point 41 ((37,dst+s.right 0+d)::(40,dst+s.right 1+d)::(20,s.components)::(32,0)::
    (dual s dst c k ++ saved s src c k))

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}

theorem beginAt (h : s.Valid)
    (a : Args s src dst ((prog s src dst heap).env t) (prog s src dst heap).init) :
    let P := prog s src dst heap
    Through P t (input s) blank P.init (P.env t).start P.init
      (atTest s src dst t.1 t.2) := by
  have cta : extend (t.1.val%s.tiles) = t.1.val := by
    rw [Nat.mod_eq_of_lt (tile_lt t.1),extend_eq (by
      have := tile_lt t.1; have := h.tiles_range; omega)]
  have guard := congrArg (fun i => bit (Cmp.eq.on 64 true (highWord i) 0)) (active_code h t)
  refine through (C:=norm_v_kernel.body)
    (path:=.block 20 [.load src,.load dst,.load s.width,.load s.n,.load s.components] .stop) rfl ?_
  exact path%[1,Word.load_param a.src allow [],Word.load_param a.dst allow [],8,
    Word.load_param a.width allow [],Word.load_param a.n allow [],4,
    Word.load_param a.components allow [],2,rfl,rfl,congrArg some guard,rfl,rfl,rfl,
    congrArg some cta,congrArg some (Nat.mod_eq_of_lt t.2.isLt),
    congrArg some (Nat.mod_eq_of_lt t.2.isLt),rfl,congrArg some (index_code h t),
    congrArg some (wide_eq (w32 h) (n32 h)),congrArg some (active_code h t),rfl,True.intro]

theorem division (h : s.Valid) (src dst : ℕ) (heap : List Alloc) (t : Lanes s) :
    let P := prog s src dst heap
    Through P t (input s) blank P.init (atTest s src dst t.1 t.2) P.init
      (atRem s src dst t.1 t.2) := by
  let i := active s t.1 t.2
  have lt : i < 2^64 := (active_lt h t).trans_le (h.cells_range.2.trans (by decide))
  have hn := n32 h
  by_cases short : i < 2^32
  · have g := (highWord_test lt).trans (decide_eq_true short)
    have d : Exact (.rem 32 false) 2 [IntOp.narrow i,IntOp.narrow (extend s.n)] := by
      rw [extend_eq hn,narrow_eq hn]; exact exact_rem 32 _ h.n_pos hn
    have r : extend (IntOp.narrow i%2^32%(IntOp.narrow (extend s.n)%2^32)) = i%s.n := by
      rw [extend_eq hn,down_rem short h.n_pos hn]
    refine through (C:=norm_v_kernel.body) (path:=.branch true (.block 4 [] .stop)) rfl ?_
    exact path%[congrArg some g,2,d,1,rfl,rfl,congrArg some r,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · have g := (highWord_test lt).trans (decide_eq_false short)
    have d : Exact (.rem 64 false) 2 [i,extend s.n] := by
      rw [extend_eq hn]; exact exact_rem 64 _ h.n_pos (by omega)
    have r : i%2^64%(extend s.n%2^64) = i%s.n := by
      rw [extend_eq hn,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega : s.n < 2^64)]
    refine through (C:=norm_v_kernel.body) (path:=.branch false (.block 1 [] (.branch true .stop))) rfl ?_
    exact path%[congrArg some g,d,rfl,rfl,rfl,congrArg some r,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem addresses (h : s.Valid) (placed : Placed heap) (layout : Layout s src dst heap)
    (a : Args s src dst ((prog s src dst heap).env t) (prog s src dst heap).init) :
    let P := prog s src dst heap
    Through P t (input s) blank P.init (atRem s src dst t.1 t.2) P.init
      (atRead s src dst t.1 t.2) := by
  let i := active s t.1 t.2
  have r := argCell_eq h (active_lt h t)
  have hi := cell_lt h (active_lt h t) s.components_range.1
  obtain ⟨loAddr,hiAddr⟩ := pointer h placed layout
  have eq (l p : ℕ) (hl : l < 2) (e : p = dst+s.right l) :
      (p+(argCell i (i%s.n) s.components <<< 2)%2^64)%2^64 =
      dst+s.right l+4*cell s i 0 := by
    rw [e,show argCell i (i%s.n) s.components = cell s i 0 from r,
      Nat.shiftLeft_eq,Nat.mul_comm (cell s i 0),Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt ((layout.right l hl).lt placed (by decide) hi)
  refine through (C:=norm_v_kernel.body) (path:=.block 14 [.load s.stride] .stop) rfl ?_
  exact path%[4,Word.load_param a.stride allow [],9,rfl,rfl,
    congrArg some (eq 0 _ (by decide) loAddr),congrArg some (eq 1 _ (by decide) hiAddr),
    rfl,rfl,congrArg some r,rfl,congrArg some loAddr,congrArg some hiAddr,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

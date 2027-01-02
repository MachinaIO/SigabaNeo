import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitStore
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitWindow

/-! # Initialization loop for all eleven signed planes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

open Rows
variable {s : Shape} {i j src dst : ℕ} {R W : Loc → Prop} {heap : List Alloc}
  {v : ℕ → ℤ} {u : Cell.Threads s}

def regsAt (dst i : ℕ) (z : ℤ) (j : ℕ) : Bindings :=
  [(5,dst),(11,i),(12,262160),(18,dst),(29,ofInt 64 z),(30,ofInt 64 (z/2^64)),
   (31,narrow (ofInt 64 z)),(32,0),(33,upCount j),(34,downCount j),
   (35,(2^32+10-j)%2^32),(36,2^32-11+j),(37,j)]

def atLoop (dst i : ℕ) (z : ℤ) (j : ℕ) := point 35 (regsAt dst i z j)
def selected (s : Shape) (dst i : ℕ) (z : ℤ) (j : ℕ) :=
  point 54 ((41,get s.scale z j)::regsAt dst i z j)
def ready (s : Shape) (dst i : ℕ) (z : ℤ) (j : ℕ) :=
  point 69 ((55,s.n)::(58,i/s.n)::(60,i%s.n)::(41,get s.scale z j)::regsAt dst i z j)
def saved (dst i : ℕ) (z : ℤ) (j : ℕ) := point 96 (regsAt dst i z j)

section
variable {T : Type} {P : Machine T} {t : T} (code : (P.env t).code = init_digits_kernel.body)
    (a : Args s src dst (P.env t) P.init) (par : ∀ l, Word.Param l → R l) (es : List Word.Edit)

include code a par

theorem select_run (z : ℤ) (i j : ℕ) :
    let M := Word.patch P.init es
    Through P t R W M (atLoop dst i z j) M (selected s dst i z j) := by
  by_cases pad : blank s.scale j = true
  · simp only [selected,get,ite_eq_left pad]
    refine through (path:=.block 4 [.load s.scale] (.branch true .stop)) code ?_
    exact path%[Word.load_param a.scale par es,3,congrArg some pad,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,True.intro]
  · simp only [selected,get,ite_eq_right pad]
    refine through (path:=.block 4 [.load s.scale] (.branch false (.block 14 [] .stop))) code ?_
    exact path%[Word.load_param a.scale par es,3,congrArg some (Bool.eq_false_iff.mpr pad),14,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,True.intro]

theorem divide (h : s.Valid) (hi : i < s.cells) (z : ℤ) (j : ℕ) :
    let M := Word.patch P.init es
    Through P t R W M (selected s dst i z j) M (ready s dst i z j) := by
  have lt : i < 2^64 := by have := h.cells_range; omega
  have hn : s.n < 2^32 := by have := h.n_le; omega
  have fit : s.n < 2^64 := by omega
  by_cases short : i < 2^32
  · have g := (highWord_test lt).trans (decide_eq_true short)
    have e := Lift.split_narrow h short
    have d : Exact (.div 32 false) 2 [narrow i,narrow s.n] := by
      rw [narrow_eq hn]; exact exact_div 32 _ h.n_pos hn
    rw [extend_eq hn] at e
    refine through (path:=.block 3 [.load s.n] (.branch true (.block 7 [] .stop))) code ?_
    exact path%[Word.load_param a.n par es,2,congrArg some g,2,d,4,rfl,rfl,rfl,
      congrArg some e.1,congrArg some e.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro]
  · have g := (highWord_test lt).trans (decide_eq_false short)
    have e := Lift.split_wide h lt
    rw [extend_eq hn] at e
    refine through (path:=.block 3 [.load s.n] (.branch false (.block 3 [] (.branch true .stop)))) code ?_
    exact path%[Word.load_param a.n par es,2,congrArg some g,exact_div 64 _ h.n_pos fit,2,rfl,
      rfl,rfl,rfl,congrArg some e.1,congrArg some e.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro]
end

theorem store_run (h : s.Valid) (placed : Placed heap) (o : Output s dst heap)
    (adm : (call s src dst heap).Admits init_digits_kernel) (hi : x u < s.cells) (hj : j < planes)
    (a : Args s src dst ((prog s src dst heap).env u) (prog s src dst heap).init)
    (par : ∀ l, Word.Param l → R l)
    (can : ∀ l, Word.touches (writes s (value s v) (x u)) l → W l) :
    let P := prog s src dst heap
    let e := edits s (value s v) (x u)
    let M := Word.patch P.init (e j)
    let N := Word.patch P.init (e (j+1))
    Through P u R W M (ready s dst (x u) (v (x u)) j) N (saved dst (x u) (v (x u)) j) := by
  let P := prog s src dst heap
  let i := x u
  let f := value s v
  let e := edits s f i j
  let M := Word.patch P.init e
  let L := (store s f i j false).apply M
  let N := (store s f i j true).apply L
  have atWord := at_lt h hi hj
  have put (z : Bool) (l : Loc) (hl : (store s f i j z).covers l) : W l :=
    can l ⟨_,mem.mpr ⟨j,hj,z,rfl⟩,hl⟩
  have low : Written W M L (Store (P.env u) L (.sp .global) 4
      (dst+4*atIndex s i j) (f i j % (Shape.main:ℤ)).toNat) :=
    Word.store _ _ (o.lo.locate adm ordinary u.1 u.2 (show 0 < 4 by decide) atWord) (put false)
  have upper : Written W L N (Store (P.env u) N .generic 4
      (dst+4*(s.stride*s.n)+4*atIndex s i j) (f i j % (Shape.aux:ℤ)).toNat) :=
    Word.store _ _ (o.hi.generic placed adm ordinary rfl u.1 u.2 (show 0 < 4 by decide) atWord) (put true)
  let top := bit (Cmp.eq.on 32 true (2^32-11+j) 4294967295)
  have ht : top = if j = 10 then 1 else 0 := by
    unfold planes at hj
    exact eq_top _ (by omega) (by decide) (by omega)
  have code (p : ℕ) (hp : 2^24 ≤ p) (hp' : p < 2^32) :
      digitCode p (get s.scale (v i) j) top = (f i j % (p:ℤ)).toNat := by
    rw [digitCode_eq hp hp' ht,get_eq _ h.gap_le.2 hj]
    rfl
  have lo : ptr dst (atIndex s i j) 2 = dst+4*atIndex s i j := ptr_eq (o.lo.lt placed (by decide) atWord)
  have up := Lift.upper_ptr h (o.hi.lt placed (by decide) atWord)
  have ix := codeIndex_eq h hi hj
  dsimp only [i] at lo low upper code
  rw [← lo,← ix,← code _ (by decide) (by decide)] at low
  rw [← up,← ix,← code _ (by decide) (by decide)] at upper
  have stride := Word.load_param a.stride par (e++[store s f i j false])
  have n := Word.load_param a.n par (e++[store s f i j false])
  simp only [Word.patch,List.foldl_append,List.foldl_cons,List.foldl_nil] at stride n
  dsimp only
  rw [edits]
  simp only [Word.patch,List.foldl_append,List.foldl_cons,List.foldl_nil]
  refine through (C:=init_digits_kernel.body)
    (path:=.block 27 [.store L,.load s.stride,.load s.n,.store N] .stop) rfl ?_
  exact path%[17,low,2,stride,n,4,upper,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceRead

/-! # The carry loop emits exactly eleven shifted digits -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

open Planes Rows
variable {s : Shape} {i j dst : ℕ} {R W : Loc → Prop} {heap : List Alloc}
  {f : Source} {u : Cell.Threads s}

private theorem store_run (h : s.Valid) (placed : Placed heap) (o : Output s dst heap)
    (adm : (call s dst heap).Admits advance_kernel) (hi : x u < s.cells) (hj : j < limit s)
    (emit : skip s < j) (a : Args s dst ((prog s dst heap).env u) (prog s dst heap).init)
    (par : ∀ l, Word.Param l → R l)
    (can : ∀ l, Word.touches (writes s (value s f) (x u)) l → W l) :
    let P := prog s dst heap
    let m := memory s P.init f (x u)
    let r := term f (x u)
    Through P u R W (m j) (ready s dst (x u) j r) (m (j+1)) (again s dst (x u) j r) := by
  let P := prog s dst heap
  let i := x u
  let r := term f i
  let d := target s j
  let g := value s f
  let es := edits s g i d
  let M := Word.patch P.init es
  let L := (store s g i d false).apply M
  let N := (store s g i d true).apply L
  have hd := target_lt hj
  have atWord := at_lt h hi hd
  have put (z : Bool) (l : Loc) (hl : (store s g i d z).covers l) : W l :=
    can l ⟨_,mem.mpr ⟨d,hd,z,rfl⟩,hl⟩
  have loPut : Written W M L (Store (P.env u) L (.sp .global) 4
      (dst+4*atIndex s i d) (g i d % (Shape.main:ℤ)).toNat) :=
    Word.store _ _ (o.lo.locate adm ordinary u.1 u.2 (show 0 < 4 by decide) atWord) (put false)
  have hiPut : Written W L N (Store (P.env u) N .generic 4
      (dst+4*(s.stride*s.n)+4*atIndex s i d) (g i d % (Shape.aux:ℤ)).toNat) :=
    Word.store _ _ (o.hi.generic placed adm ordinary rfl u.1 u.2 (show 0 < 4 by decide) atWord) (put true)
  let top := bit (Cmp.eq.on 32 true (index s j) 10)
  have ht : top = if d = 10 then 1 else 0 :=
    eq_top _ (by unfold index; exact Nat.mod_lt _ (by decide)) (by decide)
      (by rw [index_eq h hj emit])
  have code (p : ℕ) (hp : 2^24 ≤ p) (hp' : p < 2^32) :
      digitCode p (merge s r j) top = (g i d % (p:ℤ)).toNat := by
    rw [digitCode_eq hp hp' ht,merge_eq s r emit]
    rfl
  have lo : ptr dst (atIndex s i d) 2 = dst+4*atIndex s i d :=
    ptr_eq (o.lo.lt placed (by decide) atWord)
  have up := Lift.upper_ptr h (o.hi.lt placed (by decide) atWord)
  have ix : codeIndex s.n (i/s.n) (i%s.n) (index s j) = atIndex s i d := by
    rw [index_eq h hj emit,codeIndex_eq h hi hd]
  dsimp only [i,d] at lo loPut hiPut code ix
  rw [← lo,← ix,← code _ (by decide) (by decide)] at loPut
  rw [← up,← ix,← code _ (by decide) (by decide)] at hiPut
  have stride := Word.load_param a.stride par (es++[store s g i d false])
  have n := Word.load_param a.n par (es++[store s g i d false])
  simp only [Word.patch,List.foldl_append,List.foldl_cons,List.foldl_nil] at stride n
  have eq : target s (j+1) = target s j + 1 := by unfold target; omega
  dsimp only [memory]
  rw [eq,edits]
  simp only [Word.patch,List.foldl_append,List.foldl_cons,List.foldl_nil]
  refine through (C:=advance_kernel.body)
    (path:=.block 30 [.store L,.load s.stride,.load s.n,.store N] .stop) rfl ?_
  exact path%[20,loPut,2,stride,n,4,hiPut,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro]

theorem emit_run (h : s.Valid) (placed : Placed heap) (o : Output s dst heap)
    (adm : (call s dst heap).Admits advance_kernel) (hi : x u < s.cells) (hj : j < limit s)
    (a : Args s dst ((prog s dst heap).env u) (prog s dst heap).init)
    (par : ∀ l, Word.Param l → R l)
    (can : ∀ l, Word.touches (writes s (value s f) (x u)) l → W l) :
    let P := prog s dst heap
    let m := memory s P.init f (x u)
    let r := term f (x u)
    Through P u R W (m j) (carriedAt s dst (x u) j r) (m (j+1)) (again s dst (x u) j r) := by
  let P := prog s dst heap
  let r := term f (x u)
  let es := edits s (value s f) (x u) (target s j)
  let M := Word.patch P.init es
  have lim := limit_le h
  have guard := gt (show j < 2^32 by omega) (show skip s < 2^32 by unfold limit at lim; omega)
  by_cases emit : skip s < j
  · have g := guard.trans (decide_eq_true emit)
    have branch : Through P u R W M (carriedAt s dst (x u) j r) M (writeAt s dst (x u) j r) := by
      refine through (C:=advance_kernel.body) (path:=.block 3 [] (.branch true .stop)) rfl ?_
      exact path%[3,congrArg some g,rfl,rfl,congrArg some (low_eq r j),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      True.intro]
    have pos := project (P:=P) (t:=u) (W:=W) rfl a par es h hi r j true
    exact (branch.chain pos).chain (store_run h placed o adm hi hj emit a par can)
  · have g := guard.trans (decide_eq_false emit)
    have eq : target s (j+1) = target s j := by unfold target; omega
    dsimp only [memory]
    rw [eq]
    refine through (C:=advance_kernel.body)
      (path:=.block 3 [] (.branch false (.branch true .stop))) rfl ?_
    exact path%[3,congrArg some g,rfl,rfl,rfl,congrArg some (low_eq r j),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem tail_run {T : Type} {P : Machine T} {t : T} {M : Mem}
    (code : (P.env t).code = advance_kernel.body) (h : s.Valid) (hj : j < limit s) (dst i : ℕ)
    (r : ℕ → ℤ) (ok : ∀ k < planes, |r k| ≤ 2^61) :
    Through P t R W M (again s dst i j r) M
      (if j+1 < limit s then beginAt s dst i (j+1) r else point 134 []) := by
  have lim := limit_le h
  have inc : (j+1)%2^32 = j+1 := Nat.mod_eq_of_lt (by omega)
  have guard : taken (bit (Cmp.lt.on 32 false ((j+1)%2^32) (limit s))) = decide (j+1 < limit s) := by
    simp only [taken_bit,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,inc,
      Nat.mod_eq_of_lt (show limit s < 2^32 by omega),Int.ofNat_lt]
  split
  · rename_i more
    have step : (index s j+1)%2^32 = index s (j+1) := by
      rw [index,index,Nat.mod_add_mod,add_assoc]
    refine through (path:=.block 5 [] (.branch true .stop)) code ?_
    exact path%[5,congrArg some (guard.trans (decide_eq_true more)),rfl,rfl,
      congrArg some (carry_eq r ok j),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some step,rfl,congrArg some inc,True.intro]
  · rename_i last
    refine through (path:=.block 5 [] (.branch false .stop)) code ?_
    exact path%[5,congrArg some (guard.trans (decide_eq_false last)),rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance

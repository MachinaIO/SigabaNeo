import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormDispatch

/-! # Reading the selected Gram planes and recovering the signed entry -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def recovered (s : Shape) (key c k j : ℕ) (x v : ℤ) :=
  point 107 ((79,lo v)::saved s key c k j x)

def loaded (s : Shape) (key c k j : ℕ) (x : ℤ) (a b : ℕ) :=
  point 93 ((89,extend a)::(90,(a+1811939329)%2^32)::(91,b)::saved s key c k j x)

variable {s : Shape} {key c k j i : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ}

theorem combine {a b : ℕ} {M : Mem} (ha : a < 2^32) (hb : b < 2^32) (j : ℕ) (x : ℤ) :
    let P := prog s key heap
    Through P t (localRead s t) (writes s t) M (loaded s key t.1 t.2 j x a b) M
      (recovered s key t.1 t.2 j x (recover a b)) := by
  refine through (C:=norm_kernel.body) (path:=.block 14 [] .stop) rfl ?_
  exact path%[14,rfl,rfl,congrArg some (wordPairCode_eq ha hb),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

def dualReady (s : Shape) (key c k j : ℕ) (x : ℤ) :=
  point 89 ((87,key+s.gram 0+4*pos s c k j)::saved s key c k j x)

theorem toFirst (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (hj : j < visits s t.2) (x : ℤ) {M : Mem} :
    let P := prog s key heap
    let src := point 81 ((58,extend s.m)::
      (dualParams s key t.1 t.2 j ++ saved s key t.1 t.2 j x))
    Through P t (localRead s t) (writes s t) M src M (dualReady s key t.1 t.2 j x) := by
  have hi := inside t.1 ((active t.2.isLt).mp hj)
  refine through (C:=norm_kernel.body) (path:=.block 8 [] .stop) rfl ?_
  exact path%[8,rfl,rfl,congrArg some (firstAddr_eq h placed buf hi),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

theorem getPair {M : Mem} {a b : ℕ} (x : ℤ)
    (low : Load ((prog s key heap).env t) (localRead s t) M .generic 4
      (disp (key+s.gram 0+4*pos s t.1 t.2 j)) a)
    (read : Load ((prog s key heap).env t) (localRead s t) M .generic 4
      (disp (key+s.gram 1+4*pos s t.1 t.2 j)) b) :
    let P := prog s key heap
    Through P t (localRead s t) (writes s t) M (dualReady s key t.1 t.2 j x)
      M (loaded s key t.1 t.2 j x a b) := by
  refine through (C:=norm_kernel.body) (path:=.block 4 [.load a,.load b] .stop) rfl ?_
  exact path%[low,2,read,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro]

theorem left (hi : i < span s) (t : Lanes s) {l : Loc}
    (hb : bytes 6 (s.gram 0+4*i) 4 l) : localRead s t l := by
  obtain ⟨b,hb,rfl⟩ := hb
  exact .inl (.inr (.inl ⟨4*i+b,by omega,by rw [Nat.add_assoc]⟩))

theorem fetch (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (adm : (call s key heap).Admits norm_kernel) (v : Data s (prog s key heap).init f g)
    (hj : j < visits s t.2) (x : ℤ) :
    let i := pos s t.1 t.2 j
    let P := prog s key heap
    let M := Word.patch P.init (edits s f g t j)
    Through P t (localRead s t) (writes s t) M (chosen s key t.1 t.2 j x) M
      (recovered s key t.1 t.2 j x (value s f g i)) ∧ |value s f g i| < 2^63 := by
  have hi := inside t.1 ((active t.2.isLt).mp hj)
  have d := available (t:=t) v hj
  have read := d.load ((buf.gram 1 (by decide)).generic placed adm ordinary rfl t.1 t.2 (by decide) hi)
    (R:=localRead s t) (fun _ => right hj)
  rw [← disp_eq ((buf.gram 1 (by decide)).lt placed (by decide) hi)] at read
  let i := pos s t.1 t.2 j
  dsimp only
  unfold chosen value
  cases e : s.wideGram
  · refine ⟨?_,center_bound _⟩
    refine through (C:=norm_kernel.body) (path:=.block 5 [.load (g i)] (.branch true .stop)) rfl ?_
    exact path%[read,4,rfl,rfl,rfl,congrArg some (center_eq d.1),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · have a := (v.fst e _ hi).patch_of (es:=edits s f g t j) (by
      rw [edit_wide e]; simp [Word.touches])
    have low := a.load ((buf.gram 0 (by decide)).generic placed adm ordinary rfl t.1 t.2 (by decide) hi)
      (R:=localRead s t) (fun _ => left hi t)
    rw [← disp_eq ((buf.gram 0 (by decide)).lt placed (by decide) hi)] at low
    have pair := getPair (s:=s) (key:=key) (heap:=heap) (j:=j) (t:=t)
      (M:=Word.patch (prog s key heap).init (edits s f g t j)) x low read
    have front := toFirst h placed buf hj x (M:=Word.patch (prog s key heap).init (edits s f g t j))
    have arith := combine (t:=t) (key:=key) (heap:=heap) (a:=f i) (b:=g i)
      (M:=Word.patch (prog s key heap).init (edits s f g t j)) a.1 d.1 j x
    have endAt := (front.chain pair).chain arith
    have lim := recover_bound (a:=f i) a.1 (g i)
    simp only [ite_true]
    exact ⟨endAt,lim⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

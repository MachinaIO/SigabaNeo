import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormRecover

/-! # Accumulating a signed magnitude and optionally canonicalizing the second plane -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

open WideOp (limbsOf total total_eq)

def accumulated (s : Shape) (key c k j : ℕ) (x v : ℤ) :=
  point 121 ((79,lo v)::saved s key c k j (x+|v|))

variable {s : Shape} {key j i : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ}

theorem accumulate {M : Mem} {v : ℤ} (x : ℤ) (j : ℕ) (hv : |v| < 2^63) :
    let P := prog s key heap
    Through P t (localRead s t) (writes s t) M (recovered s key t.1 t.2 j x v) M
      (accumulated s key t.1 t.2 j x v) := by
  let sh := AluOp.apply (.shr 64 true) [magnitude (lo v),63]
  have e : total (limbsOf x) (magnitude (lo v),sh) = limbsOf (x+|v|) := by
    unfold sh
    rw [magnitude_eq hv,sign_limb (a:=|v|) (by rwa [abs_abs])]
    exact total_eq _ _
  refine through (C:=norm_kernel.body) (path:=.block 14 [] .stop) rfl ?_
  exact path%[14,rfl,rfl,rfl,rfl,rfl,congrArg some (congrArg Prod.fst e),
    congrArg some (congrArg Prod.snd e),rfl,rfl,rfl,rfl,rfl,True.intro]

theorem publish (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (adm : (call s key heap).Admits norm_kernel)
    (arg : Args s key ((prog s key heap).env t) (prog s key heap).init)
    (hj : j < visits s t.2) (x : ℤ) :
    let v := value s f g (pos s t.1 t.2 j)
    let P := prog s key heap
    let M := Word.patch P.init (edits s f g t j)
    let N := Word.patch P.init (edits s f g t (j+1))
    Through P t (localRead s t) (writes s t) M (accumulated s key t.1 t.2 j x v)
      N (increment key t.1 t.2 j (x+|v|)) := by
  have test := (WideOp.tests h).2
  let es := edits s f g t j
  dsimp only
  cases e : s.wideGram
  · rw [e] at test
    have hi := inside t.1 ((active t.2.isLt).mp hj)
    let i := pos s t.1 t.2 j
    let v := value s f g i
    let M := Word.patch (prog s key heap).init es
    let N := Word.put M 6 (s.gram 1+4*i) 4 (normalize v)
    have w := Word.store M (normalize v)
      ((buf.gram 1 (by decide)).generic placed adm ordinary rfl t.1 t.2 (by decide) hi)
      (W:=writes s t) (fun _ hb => ⟨e,j,hj,hb⟩)
    rw [← disp_eq ((buf.gram 1 (by decide)).lt placed (by decide) hi)] at w
    have p : N = Word.patch (prog s key heap).init (edits s f g t (j+1)) := by
      rw [edit_one e,Word.patch,List.foldl_append]
      rfl
    refine through (C:=norm_kernel.body)
      (path:=.block 29 [.vector [s.m,s.sampling.radius],.load s.n]
        (.branch false (.block 5 [.store N] .stop))) rfl ?_
    exact path%[rfl,Word.vector_param arg.secret allow es,1,Word.load_param arg.n allow es,
      26,congrArg some test,4,w,p,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · rw [e] at test
    have p : Word.patch (prog s key heap).init es =
        Word.patch (prog s key heap).init (edits s f g t (j+1)) := by
      unfold es; rw [edit_wide e,edit_wide e]
    refine through (C:=norm_kernel.body)
      (path:=.block 29 [.vector [s.m,s.sampling.radius],.load s.n] (.branch true .stop)) rfl ?_
    exact path%[rfl,Word.vector_param arg.secret allow es,1,Word.load_param arg.n allow es,
      26,congrArg some test,p,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

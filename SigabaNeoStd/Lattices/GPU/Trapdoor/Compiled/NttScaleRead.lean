import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttCopyWrite

/-! # Reading the final coefficients and the inverse length -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


def Job.scaleRead (d : Job) (b : Plan) (i : ℕ) :=
  Stride.access (d.readOnly b) (d.output.cell b.w) i

def Job.finalStage (d : Job) (b : Plan) := d.stages b.w b.n b.inv b.n.log2

def Frame.value (b : Plan) (d : Job) (t : b.Lanes) (i : ℕ) := point 387
  ((276,d.finalStage b i)::(272,i)::(274,b.dst t.1+b.w*i)::(275,test b.w)::scaling b d t)

theorem scaleStart (u : Setup b d heap t.1) :
    Through (b.prog heap) t blank blank M (Frame.beginLast b d t) M (Frame.last b d t t.2) := by
  have g := outside_eq (show t.2.val < 2^32 by omega) u.valid.n32
  rw [Frame.last]
  split
  · refine through (C:=transform_kernel.body)
      (path:=.branch false (.block 4 [] .stop)) rfl ?_
    exact path%[congrArg some (g.trans (decide_eq_false (by omega))),4,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (dst_eq u),kept% 2]
  · refine through (C:=transform_kernel.body) (path:=.branch true .stop) rfl ?_
    exact path%[congrArg some (g.trans (decide_eq_true (by omega))),rfl,rfl,True.intro]

theorem scaleLoad (u : Setup b d heap t.1) (hi : i < b.n) :
    let M := d.stageAt b heap b.n.log2
    Through (b.prog heap) t (d.scaleRead b i) blank M (Frame.scale b d t i) M
      (Frame.value b d t i) := by
  have idx := extend_eq (u.idx32 hi)
  have eq : (b.dst t.1+b.w*extend i%2^64)%2^64 = b.dst t.1+b.w*i := by
    rw [idx,u.address hi]
  have ptr := (disp_eq (eq.trans_lt (u.dst_lt hi))).trans eq
  have rd := u.read (t:=t) hi b.n.log2 (R:=d.scaleRead b i) (fun _ => Or.inr)
  by_cases small : b.w = 4
  · refine through (C:=transform_kernel.body)
      (path:=.block 4 [] (.branch true (.block 1 [.load (d.finalStage b i)] (.branch true .stop))))
      rfl ?_
    exact path%[4,congrArg some (takesFour u.valid small),loadEq rd small ptr,rfl,rfl,rfl,rfl,
      congrArg some idx,congrArg some eq,kept% 11]
  · refine through (C:=transform_kernel.body)
      (path:=.block 4 [] (.branch false (.branch true (.block 1 [.load (d.finalStage b i)] .stop))))
      rfl ?_
    exact path%[4,congrArg some (takesEight u.valid small),rfl,loadEq rd
      (u.valid.width.resolve_left small) ptr,rfl,rfl,rfl,congrArg some idx,congrArg some eq,kept% 11]

theorem scaleArgs (u : Setup b d heap t.1) (i : ℕ) :
    let M := d.stageAt b heap b.n.log2
    Through (b.prog heap) t (d.scaleRead b i) blank M (Frame.value b d t i) M
      (Frame.divideLengthIn b d t i (b.dst t.1+b.w*i) (d.finalStage b i)
        (d.roots (2*b.n)) (d.roots (2*b.n+1))) := by
  have a := u.current (t:=t) b.n.log2
  have get (j : ℕ) (hj : j < 2*b.n+2) :
      Load ((b.prog heap).env t) (d.scaleRead b i) (d.stageAt b heap b.n.log2) (.sp .global)
        8 (IntOp.disp (b.table t.1+8*j)) (d.roots j) := by
    rw [disp_eq (u.table_lt hj)]
    exact u.root hj (fun _ h => u.stays _ _ (.inr h)) (fun _ h => .inl (.inr h))
  have params : ∀ l, Word.Param l → d.scaleRead b i l := fun _ h => .inl (.inl h)
  have lim := u.valid.z16 t.1
  have p (k : ℕ) (hk : k ≤ 384) :
      ofInt 64 ((↑(b.twBase t.1+1536:ℕ):ℤ)+↑k) = b.twBase t.1+(1536+k) :=
    paramShift (by omega) (by unfold Plan.twBase; omega)
  refine through (C:=transform_kernel.body) (path:=.block 7
    [.load (b.table t.1+8*(2*b.n)),.load (d.roots (2*b.n)),
      .load (b.table t.1+8*(2*b.n+1)),.load (d.roots (2*b.n+1))] .stop) rfl ?_
  exact path%[byParam a.inv params (p 256 (by decide)),1,get _ (by omega),
    byParam a.fac params (p 384 (by decide)),1,get _ (by omega),1,rfl,rfl,kept% 17]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

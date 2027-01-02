import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttCopyRead

/-! # Width-dependent stores to a transform row -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


/-- Check the two short paths around a store, including both jump targets.
The tail of the register cut is identical for both widths. -/
scoped macro "write_word" b:ident h:ident lim:ident wr:ident p:num v:num k:num l:num
    a:term:arg x:term:arg rest:term:arg count:num : tactic =>
  `(tactic| (
    by_cases small : ($b).w = 4
    · refine Through.precede (y:=point $k (($p,$a)::($v,$x)::$rest)) ?_ ?_
      · refine through (C:=transform_kernel.body) (path:=.branch true .stop) rfl ?_
        exact path%[congrArg some (takesFour $h small),rfl,rfl,rfl,rfl,kept% $count]
      · refine Sends.thenPure (y:=point ($k+1) $rest) ?_ ?_
        · exact Sends.single (ptr:=.disp $p 64 0) (val:=.reg $v) rfl
            (congrArg some (disp_eq $lim)) rfl (storeEq $wr small rfl) rfl (kept% $count)
        · refine through (C:=transform_kernel.body) (path:=.branch true .stop) rfl ?_
          exact path%[rfl,rfl,rfl,kept% $count]
    · refine Through.precede (y:=point $l (($p,$a)::($v,$x)::$rest)) ?_ ?_
      · refine through (C:=transform_kernel.body)
          (path:=.branch false (.branch true .stop)) rfl ?_
        exact path%[congrArg some (takesEight $h small),rfl,rfl,rfl,rfl,rfl,kept% $count]
      · exact Sends.single (ptr:=.disp $p 64 0) (val:=.reg $v) rfl
          (congrArg some (disp_eq $lim)) rfl (storeEq $wr (($h).width.resolve_left small) rfl)
          rfl (kept% $count)))

theorem writeInv (u : Setup b d heap t.1) (hi : i < b.n) (dir : b.inv = true) :
    let P := b.prog heap
    Sends P t (d.output.cell b.w i) P.init (d.stageAt b heap 0)
      (Frame.gotInv b d t i) (point 56 ((39,i)::Frame.copying b d t)) := by
  have h := u.valid
  have lim := u.dst_lt hi
  have wr := u.write (t:=t) hi (v:=d.stages b.w b.n b.inv 0)
    (fun _ _ => d.stages_lt ..) (x:=d.src i) (by simp [Row.stages,Row.start,dir])
  refine Through.precede (y:=point 51
    ((47,test b.w)::(46,b.dst t.1+b.w*i)::(44,d.src i)::((39,i)::Frame.copying b d t))) ?_ ?_
  · refine through (C:=transform_kernel.body) (path:=.block 3 [] .stop) rfl ?_
    exact path%[3,rfl,rfl,rfl,congrArg some (u.address hi),kept% 19]
  · write_word b h lim wr 46 44 53 55 (b.dst t.1+b.w*i) (d.src i)
      ((39,i)::Frame.copying b d t) 18

theorem writeFwd (u : Setup b d heap t.1) (hi : i < b.n) (dir : b.inv = false) :
    let P := b.prog heap
    Sends P t (d.output.cell b.w i) P.init (d.stageAt b heap 0)
      (Frame.forwardCopyOut b d t i (d.twist b.n (d.src i) i)) (point 141 ((57,i)::(50,narrow d.p)::Frame.copying b d t)) := by
  have h := u.valid
  have lim := u.dst_lt hi
  have wr := u.write (t:=t) hi (v:=d.stages b.w b.n b.inv 0)
    (fun _ _ => d.stages_lt ..) (x:=d.twist b.n (d.src i) i) (by simp [Row.stages,Row.start,dir])
  refine Through.precede (y:=point 136
    ((110,test b.w)::(109,b.dst t.1+b.w*i)::(83,d.twist b.n (d.src i) i)::((57,i)::(50,narrow d.p)::Frame.copying b d t))) ?_ ?_
  · refine through (C:=transform_kernel.body) (path:=.block 3 [] .stop) rfl ?_
    exact path%[3,rfl,rfl,rfl,congrArg some (u.address hi),kept% 20]
  · write_word b h lim wr 109 83 138 140 (b.dst t.1+b.w*i) (d.twist b.n (d.src i) i)
      ((57,i)::(50,narrow d.p)::Frame.copying b d t) 19


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

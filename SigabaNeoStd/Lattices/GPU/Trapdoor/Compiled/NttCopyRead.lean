import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttAddress
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttTwist

/-! # Reading one source word and applying the forward twist -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


namespace Frame
variable (b : Plan) (d : Job) (t : b.Lanes) (i : ℕ)
def gotInv := point 48 ((44,d.src i)::(39,i)::copying b d t)
def gotFwd := point 78 ((62,d.src i)::(57,i)::(50,narrow d.p)::copying b d t)
end Frame

local macro "copy_read" u:ident hi:ident b:ident d:ident t:ident i:ident cnt:num : tactic =>
  `(tactic| (
    have a := ($u).first (t:=$t)
    have r := ($u).input (t:=$t) $hi (R:=sourceRead $b $d $i) (fun _ => Or.inr)
    have idx := extend_eq (($u).idx32 $hi)
    have step := ($u).srcField
    by_cases small : ($b).w = 4
    · have g := takesFour ($u).valid small
      refine through (C:=transform_kernel.body)
        (path:=.block 10 [.load ($b).stride,.load (($b).limb ($t).1).src,.load ($b).w,.load ($b).w]
          (.branch true (.block 1 [.load (($d).src $i)] (.branch true .stop)))) rfl ?_
      exact path%[byParam a.src.row allowSource (step 8 (by decide)),1,
        byParam a.src.base allowSource (step 0 (by decide)),1,
        byParam a.src.step allowSource (step 24 (by decide)),3,
        byParam a.src.size allowSource (step 32 (by decide)),1,congrArg some g,
        loadEq r small (($u).sourceAddress $hi),rfl,rfl,rfl,rfl,congrArg some idx,kept% $cnt]
    · have g := takesEight ($u).valid small
      refine through (C:=transform_kernel.body)
        (path:=.block 10 [.load ($b).stride,.load (($b).limb ($t).1).src,.load ($b).w,.load ($b).w]
          (.branch false (.branch true (.block 1 [.load (($d).src $i)] .stop)))) rfl ?_
      exact path%[byParam a.src.row allowSource (step 8 (by decide)),1,
        byParam a.src.base allowSource (step 0 (by decide)),1,
        byParam a.src.step allowSource (step 24 (by decide)),3,
        byParam a.src.size allowSource (step 32 (by decide)),1,congrArg some g,rfl,
        loadEq r (($u).valid.width.resolve_left small) (($u).sourceAddress $hi),rfl,rfl,rfl,
        congrArg some idx,kept% $cnt]))

theorem readInv (u : Setup b d heap t.1) (hi : i < b.n) :
    let P := b.prog heap
    Through P t (sourceRead b d i) blank P.init (Frame.invCopy b d t i) P.init
      (Frame.gotInv b d t i) := by
  copy_read u hi b d t i 17

theorem readFwd (u : Setup b d heap t.1) (hi : i < b.n) :
    let P := b.prog heap
    Through P t (sourceRead b d i) blank P.init (Frame.fwdCopy b d t i) P.init
      (Frame.forwardCopyOut b d t i (d.twist b.n (d.src i) i)) := by
  let P := b.prog heap
  have load : Through P t (sourceRead b d i) blank P.init (Frame.fwdCopy b d t i) P.init
      (Frame.gotFwd b d t i) := by
    copy_read u hi b d t i 18
  have roots : Through P t (sourceRead b d i) blank P.init (Frame.gotFwd b d t i) P.init
      (Frame.forwardCopyIn b d t i (d.src i) (d.roots i) (d.roots (b.n+i))) := by
    obtain ⟨x,y⟩ := u.roots (t:=t) (R:=sourceRead b d i) (M:=P.init) hi
      (fun _ _ => rfl) (fun _ h => .inl (.inr h))
    refine through (C:=transform_kernel.body)
      (path:=.block 6 [.load (d.roots i),.load (d.roots (b.n+i))] .stop) rfl ?_
    exact path%[2,x,1,y,1,rfl,rfl,kept% 23]
  exact (load.chain roots).chain (forwardCopy u.args.bound (u.src64 hi)
    (u.root_lt (by omega)) (u.root_lt (by omega)) heap t i)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

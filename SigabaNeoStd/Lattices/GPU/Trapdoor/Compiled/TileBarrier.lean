import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileChoice

/-! # Reaching and resuming the warp or block barrier -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


variable {prev w : Bool}

def testing (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) (prev : Bool) :=
  if κ then I.test b d t r prev else F.test b d t r prev
def finishAt (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) :=
  if κ then I.finish b d t else F.finish b d t

theorem arrive (h : b.Tiled κ) (hr : 0 < r) (hl : r ≤ b.n.log2) (prev : Bool) (t : b.Tiles) :
    Through (b.fast κ heap) t blank blank M (testing κ b d t r prev)
      M (boundary κ b d t r prev) := by
  have lim : r < 2^32 := by have := h.high;omega
  rw [boundary,gate,ite_eq_right hr.ne']
  cases κ
  · cases e : usesWarp b false r prev
    · refine through (C:=ntt_forward_kernel.body)
        (path:=.block 15 [] (.branch false (.branch true .stop))) rfl ?_
      exact path%[15,congrArg some (fwdGuard h hr lim prev |>.trans e),rfl,rfl,rfl,rfl,rfl,congrArg some (gap_eq hr lim b),
        rfl,congrArg some (fwdBits_eq lim),congrArg some (fwdLocal_eq hr lim b),kept% 16]
    · refine through (C:=ntt_forward_kernel.body)
        (path:=.block 15 [] (.branch true .stop)) rfl ?_
      exact path%[15,congrArg some (fwdGuard h hr lim prev |>.trans e),rfl,rfl,rfl,rfl,congrArg some (gap_eq hr lim b),rfl,
        congrArg some (fwdBits_eq lim),congrArg some (fwdLocal_eq hr lim b),kept% 16]
  · cases e : usesWarp b true r prev
    · refine through (C:=ntt_inverse_kernel.body)
        (path:=.block 8 [] (.branch false (.branch true .stop))) rfl ?_
      exact path%[8,congrArg some (invGuard h hr lim prev |>.trans e),rfl,rfl,rfl,kept% 23]
    · refine through (C:=ntt_inverse_kernel.body)
        (path:=.block 8 [] (.branch true .stop)) rfl ?_
      exact path%[8,congrArg some (invGuard h hr lim prev |>.trans e),rfl,rfl,kept% 23]

theorem finalGate (h : b.Tiled κ) (t : b.Tiles) (prev : Bool) :
    Through (b.fast κ heap) t blank blank M (finishAt κ b d t)
      M (boundary κ b d t 0 prev) := by
  rw [boundary,gate,ite_eq_left rfl,usesWarp,ite_eq_left rfl]
  cases κ
  · cases e : short b
    · refine through (C:=ntt_forward_kernel.body)
        (path:=.block 1 [] (.branch false (.branch true .stop))) rfl ?_
      exact path%[1,congrArg some ((short_eq h).trans e),rfl,rfl,rfl,kept% 16]
    · refine through (C:=ntt_forward_kernel.body)
        (path:=.block 1 [] (.branch true .stop)) rfl ?_
      exact path%[1,congrArg some ((short_eq h).trans e),rfl,rfl,kept% 16]
  · cases e : short b
    · refine through (C:=ntt_inverse_kernel.body)
        (path:=.block 1 [] (.branch false (.branch true .stop))) rfl ?_
      exact path%[1,congrArg some ((short_eq h).trans e),rfl,rfl,rfl,kept% 20]
    · refine through (C:=ntt_inverse_kernel.body)
        (path:=.block 1 [] (.branch true .stop)) rfl ?_
      exact path%[1,congrArg some ((short_eq h).trans e),rfl,rfl,kept% 20]

theorem enterPass (κ : Bool) (t : b.Tiles) (hr : 0 < r) (w : Bool) :
    Through (b.fast κ heap) t blank blank M (resume (gate κ b d t r w))
      M (entered κ b d t r) := by
  rw [gate,ite_eq_right hr.ne']
  cases κ
  · cases w
    · refine through (C:=ntt_forward_kernel.body) (path:=.stop) rfl ?_
      exact path%[rfl,rfl,kept% 22]
    · refine through (C:=ntt_forward_kernel.body) (path:=.branch true .stop) rfl ?_
      exact path%[rfl,rfl,rfl,kept% 22]
  · cases w
    · refine through (C:=ntt_inverse_kernel.body) (path:=.stop) rfl ?_
      exact path%[rfl,rfl,kept% 23]
    · refine through (C:=ntt_inverse_kernel.body) (path:=.branch true .stop) rfl ?_
      exact path%[rfl,rfl,rfl,kept% 23]

theorem enterDrain (κ : Bool) (t : b.Tiles) (w : Bool) :
    Through (b.fast κ heap) t blank blank M (resume (gate κ b d t 0 w))
      M (drain κ b d t) := by
  rw [gate,ite_eq_left rfl]
  cases κ
  · cases w
    · refine through (C:=ntt_forward_kernel.body) (path:=.stop) rfl ?_
      exact path%[rfl,rfl,kept% 16]
    · refine through (C:=ntt_forward_kernel.body) (path:=.branch true .stop) rfl ?_
      exact path%[rfl,rfl,rfl,kept% 16]
  · cases w
    · refine through (C:=ntt_inverse_kernel.body) (path:=.stop) rfl ?_
      exact path%[rfl,rfl,kept% 20]
    · refine through (C:=ntt_inverse_kernel.body) (path:=.branch true .stop) rfl ?_
      exact path%[rfl,rfl,rfl,kept% 20]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

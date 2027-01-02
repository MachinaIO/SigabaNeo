import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileEnter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileButterfly

/-! # The compiled radix-two butterfly and its two stores -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

namespace F

def pairNext (b : Plan) (d : Job) (t : b.Tiles) (r g : ℕ) :=
  point 520 ((416,g)::pairRegs b d t r)

theorem onePair (w : JobPass false b d heap t.1 (gap b false r) 1 v M N) (hg : g < b.n/2) :
    let s := gap b false r
    Moves (b.fast false heap) t (fetch b t.1 s 1 g) (cells t.1 s 1 g) M N
      (pairAt b d t r g) (pairNext b d t r g) := by
  let s := gap b false r
  let z := twiddle b.n.log2 (s+1) (slot s 2 g 0)
  have p := toSlot w.u.h (j:=1) hg w.levels
  have p0 := fromBase (x:=1024) rfl (w.bound hg (k:=0) (by decide))
  have base := congrArg (fun x => plus 1024 (scaledOffset x)) p
  replace p0 := base.trans p0
  have p1 := addrNext (w.bound hg (k:=1) (by decide)) p0 rfl
  obtain ⟨tw,shp,hf⟩ := w.tw (t:=t) g (p:=1) (k:=0) le_rfl (by decide) p rfl rfl
  obtain ⟨y0,y1⟩ := twoResults d false w.lim g hf
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read (.block 35 [.load (v (slot s 2 g 1)),
        .load (v (slot s 2 g 0)),
        .load (root d.toRow (2*z)),
        .load (factor d.toRow b.n (2*z))] .stop)
      (.send (cell t.1 (slot s 2 g 0)) false
      (.send (cell t.1 (slot s 2 g 1)) false .stop))) rfl cellPair ?_
  exact path%[10,w.read (t:=t) hg (by decide : 1 < 2) p1,w.read (t:=t) hg (by decide : 0 < 2) p0,14,tw,1,shp,6,rfl,
    w.write (t:=t) hg (by decide : 0 < 2) p0 y0,True.intro,w.write (t:=t) hg (by decide : 1 < 2) p1 y1,
    True.intro,rfl,kept% 28]

end F

namespace I

def pairNext (b : Plan) (d : Job) (t : b.Tiles) (r g : ℕ) :=
  point 391 ((311,g)::pairRegs b d t r)

theorem onePair (w : JobPass true b d heap t.1 (gap b true r) 1 v M N) (hg : g < b.n/2) :
    let s := gap b true r
    Moves (b.fast true heap) t (fetch b t.1 s 1 g) (cells t.1 s 1 g) M N
      (pairAt b d t r g) (pairNext b d t r g) := by
  let s := gap b true r
  let z := twiddle b.n.log2 (s+1) (slot s 2 g 0)
  have p := toSlot w.u.h (j:=1) hg w.levels
  have p0 := fromBase (x:=1024) rfl (w.bound hg (k:=0) (by decide))
  have base := congrArg (fun x => plus 1024 (scaledOffset x)) p
  replace p0 := base.trans p0
  have p1 := addrNext (w.bound hg (k:=1) (by decide)) p0 rfl
  obtain ⟨tw,shp,hf⟩ := w.tw (t:=t) g (p:=1) (k:=0) le_rfl (by decide) p rfl rfl
  obtain ⟨y0,y1⟩ := twoResults d true w.lim g hf
  refine moves (C:=ntt_inverse_kernel.body)
    (path:=.read (.block 35 [.load (root d.toRow (2*z)),
        .load (v (slot s 2 g 1)),
        .load (factor d.toRow b.n (2*z)),
        .load (v (slot s 2 g 0))] .stop)
      (.send (cell t.1 (slot s 2 g 0)) false
      (.send (cell t.1 (slot s 2 g 1)) false .stop))) rfl cellPair ?_
  exact path%[16,tw,w.read (t:=t) hg (by decide : 1 < 2) p1,1,shp,6,w.read (t:=t) hg (by decide : 0 < 2) p0,8,rfl,
    w.write (t:=t) hg (by decide : 0 < 2) p0 y0,True.intro,w.write (t:=t) hg (by decide : 1 < 2) p1 y1,
    True.intro,rfl,kept% 29]

end I

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

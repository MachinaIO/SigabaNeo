import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileEnter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileButterfly

/-! # A full radix-four forward pass in one lane -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 8800000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

namespace F

def quadNext (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) :=
  point 467 (quadRegs b d t r)

theorem oneQuad (w : JobPass false b d heap t.1 (gap b false r) 2 v M N) :
    let s := gap b false r
    let g := t.2.val
    Moves (b.fast false heap) t (fetch b t.1 s 2 g) (cells t.1 s 2 g) M N
      (quadAt b d t r) (quadNext b d t r) := by
  let s := gap b false r
  let g := t.2.val
  have hg : g < b.n/2^2 := by change g < b.n/4; rw [threads]; exact t.2.isLt
  let z0 := twiddle b.n.log2 (s+2) (slot s 4 g 0)
  let z1 := twiddle b.n.log2 (s+2) (slot s 4 g 1)
  let z2 := twiddle b.n.log2 (s+1) (slot s 4 g 0)
  let z3 := twiddle b.n.log2 (s+1) (slot s 4 g 2)
  have e0 := toSlot w.u.h hg w.levels
  have e1 := nextSlot (w.bound hg (k:=1) (by decide)) e0 rfl
  have e2 := nextSlot (w.bound hg (k:=2) (by decide)) e0 rfl
  have p0 := (congrArg (fun x => plus 1024 (scaledOffset x)) e0).trans
    (fromBase rfl (w.bound hg (k:=0) (by decide)))
  have p1 := addrNext (w.bound hg (k:=1) (by decide)) p0 rfl
  have p2 := addrNext (w.bound hg (k:=2) (by decide)) p0 rfl
  have p3 := addrNext (w.bound hg (k:=3) (by decide)) p0 rfl
  obtain ⟨tw0,shp0,hf0⟩ := w.tw (t:=t) g (p:=2) (k:=0) (by decide) (by decide) e0 rfl rfl
  obtain ⟨tw1,shp1,hf1⟩ := w.tw (t:=t) g (p:=2) (k:=1) (by decide) (by decide) e1 rfl rfl
  obtain ⟨tw2,shp2,hf2⟩ := w.tw (t:=t) g (p:=1) (k:=0) (by decide) (by decide) e0 rfl rfl
  obtain ⟨tw3,shp3,hf3⟩ := w.tw (t:=t) g (p:=1) (k:=2) (by decide) (by decide) e2 rfl rfl
  obtain ⟨y0,y1,y2,y3⟩ := fourResults d w.lim g hf0 hf1 hf2 hf3
  refine moves (C:=ntt_forward_kernel.body)
    (path:=.read (.block 118 [.load (v (slot s 4 g 2)),
        .load (v (slot s 4 g 0)),
        .load (root d.toRow (2*z0)),
        .load (factor d.toRow b.n (2*z0)),
        .load (v (slot s 4 g 3)),
        .load (v (slot s 4 g 1)),
        .load (root d.toRow (2*z1)),
        .load (factor d.toRow b.n (2*z1)),
        .load (root d.toRow (2*z2)),
        .load (factor d.toRow b.n (2*z2)),
        .load (root d.toRow (2*z3)),
        .load (factor d.toRow b.n (2*z3))] .stop)
      (.send (cell t.1 (slot s 4 g 0)) false
      (.send (cell t.1 (slot s 4 g 1)) false
      (.send (cell t.1 (slot s 4 g 2)) false
      (.send (cell t.1 (slot s 4 g 3)) false .stop))))) rfl cellFour ?_
  exact path%[16,w.read (t:=t) hg (by decide : 2 < 4) p2,w.read (t:=t) hg (by decide : 0 < 4) p0,14,tw0,1,shp0,8,
    w.read (t:=t) hg (by decide : 3 < 4) p3,w.read (t:=t) hg (by decide : 1 < 4) p1,14,tw1,1,shp1,22,tw2,1,
    shp2,22,tw3,1,shp3,6,rfl,w.write (t:=t) hg (by decide : 0 < 4) p0 y0,True.intro,
    w.write (t:=t) hg (by decide : 1 < 4) p1 y1,True.intro,w.write (t:=t) hg (by decide : 2 < 4) p2 y2,
    True.intro,w.write (t:=t) hg (by decide : 3 < 4) p3 y3,True.intro,rfl,kept% 32]

end F

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

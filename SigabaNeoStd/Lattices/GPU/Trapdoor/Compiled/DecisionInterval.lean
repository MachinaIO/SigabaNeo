import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFilter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTrim

/-! # From integer contraction to the fast test and the saved bounds -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 40960
set_option maxHeartbeats 6700000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {F : Mem} {y : ℕ}

def Fallback (p : Plan) (heap : List Alloc) (d : Data) (x : ℕ) (M : Mem) :=
  p.Visible heap M ∧ p.Holds M 16 11 x ∧ (p.mode = .refill → p.Holds M 43 6 d.ticket)

theorem Link.bounds (b : p.Link heap d) (vis : p.Visible heap M)
    (sum : p.Holds M 16 11 x) (lo : p.Holds M 27 8 (p.low x))
    (finish : ∀ N, p.Fallback heap d x N →
      p.Post heap N F (p.filterOutput x y (p.quick d x y))) :
    p.Post heap M F (p.contracted x y) := by
  let L := p.fill M 35 8 256
  have view := vis.fill 35 8 256
  have ls := sum.far (b:=35) (k':=8) (.inl (by decide)) (fun _ _ => 256)
  have lv := lo.far (b:=35) (k':=8) (.inl (by decide)) (fun _ _ => 256)
  have old := ls.far (b:=27) (k':=8) (.inl (by decide)) (fun _ _ => p.lower x)
  have next := b.filtered (x:=x) (y:=y) (view.fill 27 8 (p.lower x)) old
    (fun N u a c => finish N ⟨u,a,c⟩)
  have room := p.room
  have after := next.fill (b.trim view.same x y) p.param (by omega)
  have scan := p.compareSlack heap x y lv (p.filled M 35 8 256)
  exact (after.pre scan (fun _ h => h.elim) (fun _ _ _ => rfl)).fill
    (p.makeSlack heap M x y) (fun _ => id) (by omega)

theorem Link.classify (b : p.Link heap d) (hx : x < 2^352)
    (retry : p.early x → F = p.flag (p.prog heap).init 4)
    (finish : ¬p.early x → ∀ M, p.Fallback heap d x M →
      p.Post heap M F (p.filterOutput x (p.tail d x) (p.quick d x (p.tail d x)))) :
    p.Post heap (p.prog heap).init F (p.gate x) :=
  b.checkWindow hx retry fun e _ v s l =>
    b.contract v s l fun _ u a c => b.bounds u a c (finish e)
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

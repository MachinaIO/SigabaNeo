import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFirstIncrement
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionNextIncrement
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionMultiply

/-! # Contraction with exact upward rounding for every valid gap -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 40960
set_option maxHeartbeats 7500000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def tail (p : Plan) (d : Data) (x : ℕ) :=
  Round.ceil (p.cap d x) p.s.gap % 2^256

theorem contractWords_mod (p : Plan) (q : ℕ) :
    p.contractWords (q%2^256) = p.contractWords q := by
  apply List.map_congr_left
  intro i hi
  rw [Window.cover (n:=8) (List.mem_range.mp hi)]

theorem increment (p : Plan) (heap : List Alloc) (M : Mem) (x y : ℕ) :
    Through (p.prog heap) lead p.readSet blank M
      (p.propagate x (y/2^p.s.gap) (Discard.need y p.s.gap)) M
      (p.contracted x (Round.ceil y p.s.gap)) := by
  by_cases r : y%2^p.s.gap = 0
  · rw [Discard.need,decide_eq_false (not_not.mpr r),Round.ceil,ite_eq_left r,Nat.add_zero]
    have hc := (p.device heap).code lead
    unfold propagate contracted contractWords carryAlong
    cases e : p.mode <;> rw [e] at hc
    · refine through (path:=.block 1 [] (.branch true .stop)) hc ?_
      exact path%[1,rfl,rfl,rfl,kept% 22]
    · refine through (path:=.block 1 [] (.branch true .stop)) hc ?_
      exact path%[1,rfl,rfl,rfl,kept% 29]
  · rw [Discard.need,decide_eq_true r,Round.ceil,ite_eq_right r]
    cases e : p.mode with
    | first => exact p.firstIncrement heap M x _ e
    | refill => exact p.nextIncrement heap M x _ e

theorem Valid.rounded (v : p.Valid) (d : Data) (x : ℕ) (heap : List Alloc)
    (src : p.Holds M 0 16 (p.cap d x)) :
    Through (p.prog heap) lead p.readSet blank M (p.productRead x) M (p.contracted x (p.tail d x)) := by
  have r := discarded x src heap p.quotient v.few
  rw [v.reconstruct] at r
  rw [tail,contracted,contractWords_mod]
  exact ((v.divide x src heap).chain r).chain (p.increment heap M x _)

theorem Link.contract {F : Mem} (b : p.Link heap d) (vis : p.Visible heap M)
    (sum : p.Holds M 16 11 x) (lo : p.Holds M 27 8 (p.low x))
    (finish : ∀ N, p.Visible heap N → p.Holds N 16 11 x → p.Holds N 27 8 (p.low x) →
      p.Post heap N F (p.contracted x (p.tail d x))) :
    p.Post heap M F (p.factor d x) := by
  have src := p.filled M 0 16 (p.cap d x)
  have k := finish _ (vis.fill 0 16 (p.cap d x))
    (sum.far (.inr (by decide)) _) (lo.far (.inr (by decide)) _)
  exact (k.before (b.valid.rounded d x heap src) (fun _ => id)).fill
    (Moves.before (b.operands vis.same x) (b.product x src M))
    (fun _ => Or.inl) (by have := p.room;omega)
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

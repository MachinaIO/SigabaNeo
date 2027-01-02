import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionNextEdge
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFirstSix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionReject
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFinish
import SigabaNeoStd.GPU.PTX.Block.Conditions

/-! # Range rejection and the common entry to contraction -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 49152
set_option maxHeartbeats 8200000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


set_option exponentiation.threshold 512

def Visible (p : Plan) (heap : List Alloc) (M : Mem) :=
  ∀ l, ¬Depot.Private l → M l = (p.prog heap).init l

theorem Visible.same (h : p.Visible heap M) : p.Same heap M :=
  fun l a => h l (fun g => private_stable g a)

theorem Visible.fill (h : p.Visible heap M) (a n x : ℕ) :
    p.Visible heap (p.fill M a n x) :=
  fun l hl => (Depot.image_public _ _ _ _ _ hl).trans (h l hl)

theorem initialVisible (p : Plan) (heap : List Alloc) : p.Visible heap (p.prog heap).init :=
  fun _ _ => rfl

theorem total_lt (p : Plan) (d : Data) : p.total d < 2^352 := by
  unfold total
  have h := p.count_pos
  cases e : p.count with
  | zero => omega
  | succ n =>
    rw [Context.total,Mode.update_eq]
    exact (show ∀ a : ℤ, (a % 2^352).toNat < 2^352 by
      intro a
      have := Int.emod_lt_of_pos a (show (0:ℤ) < 2^352 by decide)
      omega) _

def early (p : Plan) (x : ℕ) := p.mode = .first ∧ 63 < Fixed.word (p.low x) 7

theorem compareTop (x : ℕ) :
    taken (bit (Cmp.gt.on 32 false (Fixed.word x 7) 63)) = decide (63 < Fixed.word x 7) := by
  rw [taken_bit]
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Int.ofNat_lt,
    Nat.mod_eq_of_lt (Fixed.word_lt _ _)]
  rfl

theorem toFactor (p : Plan) (d : Data) (h : ¬p.early x) (M : Mem) :
    Through (p.prog heap) lead blank blank M (p.cutoffTest d x) M (p.factor d x) := by
  have hc := (p.device heap).code lead
  unfold cutoffTest factor
  cases e : p.mode <;> rw [e] at hc
  · have test := (compareTop (p.low x)).trans (decide_eq_false (fun z => h ⟨e,z⟩))
    refine through (path:=.block 1 [] (.branch false (.branch true .stop))) hc ?_
    exact path%[1,congrArg some test,rfl,rfl,rfl,kept% 14]
  · have test (x : Bool) : taken (both 0 (bit x)) = false := by cases x <;> rfl
    refine through (path:=.block 2 [] (.branch false (.branch true .stop))) hc ?_
    exact path%[2,congrArg some (test _),rfl,rfl,rfl,kept% 29]

theorem Link.earlyRetry (b : p.Link heap d) (h : p.early x) (vis : p.Visible heap M) :
    p.Post heap M (p.flag (p.prog heap).init 4) (p.cutoffTest d x) := by
  have hc := (p.device heap).code lead
  have args := vis.same.args b
  have large := (compareTop (p.low x)).trans (decide_eq_true h.2)
  have store := b.writeFlag lead (atFlag p M (x:=4) (by decide))
  have go : Moves (p.prog heap) lead p.readSet p.status M (p.flag M 4)
      (p.cutoffTest d x) (haltPoint p.mode) := by
    rw [h.1] at hc
    rw [cutoffTest,haltPoint,h.1]
    refine moves (path:=.read
          (.block 1 [] (.branch true
          (.block 17 [.load p.addr.draw,.vector [p.s.width,p.s.dim],
            .load p.s.n,.vector [p.s.count,p.s.digits]] .stop)))
        (.send p.status false (.read (.branch true .stop) .stop))) hc (by simp [TransferPath.writes,blank]) ?_
    exact path%[1,congrArg some large,Word.load_param args.draw p.param [],rfl,Word.vector_param args.dimensions p.param [],
      1,Word.load_param args.n p.param [],1,rfl,Word.vector_param args.shape p.param [],11,rfl,store,True.intro,
      rfl,rfl,rfl,True.intro]
  refine issue go status_own (fun _ _ he => Word.frame _ he) ?_
  exact fun l h => Word.patch_congr (es:=[⟨3,p.s.drawStatus,4,4⟩]) (vis l h)

theorem Link.window (b : p.Link heap d) (vis : p.Visible heap M) (hx : x < 2^352)
    (src : p.Holds M 16 11 x) :
    Moves (p.prog heap) lead p.takeFrom (p.strip 27 8) M (p.fill M 27 8 (p.low x))
      p.ready (p.cutoffTest d x) := by
  have dst := p.filled M 27 8 (p.low x)
  refine Moves.before (b.shift vis.same) ?_
  cases e : p.mode with
  | first =>
    exact stepWords (i:=6) (j:=2) (b.valid.firstSix e src dst heap)
      (b.valid.firstEdge e src dst heap d hx)
  | refill =>
    exact stepWords (i:=6) (j:=2) (b.refillSix e src dst vis.same)
      (b.refillEdge e src dst vis.same hx)

theorem Link.checkWindow {F : Mem} (b : p.Link heap d) (hx : x < 2^352)
    (retry : p.early x → F = p.flag (p.prog heap).init 4)
    (finish : ¬p.early x → ∀ N, p.Visible heap N → p.Holds N 16 11 x →
      p.Holds N 27 8 (p.low x) → p.Post heap N F (p.factor d x)) :
    p.Post heap (p.prog heap).init F (p.gate x) := by
  let M := (p.prog heap).init
  have view : p.Visible heap (p.spill M x) :=
    ((p.initialVisible heap).fill 16 11 x).fill 27 8 0
  have src := p.spill_sum M x
  have actual := view.fill 27 8 (p.low x)
  refine b.postSpill (Post.fill ?_ (b.window view hx src) take_sub (by have := p.room;omega))
  by_cases h : p.early x
  · rw [retry h]
    exact b.earlyRetry h actual
  exact (finish h _ actual (src.far (.inl (by decide)) (fun _ _ => p.low x)) (p.filled _ _ _ _)).before
    (p.toFactor d h _) (fun _ e => e.elim)

theorem stopped (p : Plan) (heap : List Alloc) :
    p.Post heap (p.prog heap).init (p.prog heap).init (haltPoint p.mode) := by
  let P := p.prog heap
  refine ⟨P.init,fun _ _ => rfl,?_⟩
  intro s hs
  obtain ⟨z,r,u⟩ := stop p heap lead p.readSet P.init P.init hs
  exact Choice.Single.plain
    (Block.Spec.keep r (fun _ h => h.elim) read_own (fun _ _ _ => rfl)) u
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

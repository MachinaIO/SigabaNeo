import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionJudge
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWindow
import SigabaNeoStd.GPU.PTX.Block.Output

/-! # Local arrays and persistence of the decision inputs -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 40960
set_option maxHeartbeats 7200000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {a n y : ℕ} {F : Mem} {v z : Thread}

def cell (p : Plan) (a : ℕ) := Depot.field p.mode.frameSpace lead a

def strip (p : Plan) (a : ℕ) : ℕ → WriteSet
  | 0 => blank
  | n+1 => fun l => p.cell a l ∨ p.strip (a+1) n l

def fill (p : Plan) (M : Mem) (a n x : ℕ) :=
  Depot.image p.mode.frameSpace a n (fun _ _ => x) M

abbrev Holds (p : Plan) (M : Mem) (a n x : ℕ) :=
  Depot.Holds p.mode.frameSpace lead a n x M

theorem filled (p : Plan) (M : Mem) (a n x : ℕ) : p.Holds (p.fill M a n x) a n x :=
  Depot.holds _ lead _ _ (fun _ _ => x) _

theorem room (p : Plan) : 43 ≤ p.mode.frameSpace.words := by
  cases e : p.mode <;> decide

theorem space (p : Plan) (refill : p.mode = .refill) : p.mode.frameSpace.words = 61 := by
  rw [refill];rfl

theorem strip_iff : p.strip a n l ↔ Depot.region p.mode.frameSpace lead a n l := by
  induction n generalizing a with
  | zero => simp [strip,blank,Depot.region]
  | succ n ih =>
    simp only [strip,ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨0,by omega,h⟩
      · exact ⟨i+1,by omega,by rwa [show a+(i+1) = a+1+i by omega]⟩
    · rintro ⟨_|i,hk,h⟩
      · exact .inl h
      · exact .inr ⟨i,by omega,by rwa [show a+1+i = a+(i+1) by omega]⟩

theorem strip_own (hn : a+n ≤ p.mode.frameSpace.words) (l : Loc)
    (hl : p.strip a n l) : p.own l := .inr ((strip_iff.mp hl).whole hn)

theorem fill_same (p : Plan) (M : Mem) (x : ℕ) (l : Loc)
    (h : p.readSet l) (out : ¬p.strip a n l) : M l = p.fill M a n x l := by
  refine (Depot.outside _ _ _ _ _ _ ?_).symm
  intro near
  rcases h with h|h
  · exact private_stable near.private h
  · exact out (strip_iff.mpr (near.region h))

theorem Post.fill (h : p.Post heap (p.fill M a n x) F z)
    (go : Moves (p.prog heap) lead R (p.strip a n) M (p.fill M a n x) v z)
    (inc : ∀ l, R l → p.readSet l)
    (hn : a+n ≤ p.mode.frameSpace.words) :
    p.Post heap M F v := h.pre (go.read inc) (strip_own hn) (fill_same p M x)

def Same (p : Plan) (heap : List Alloc) (M : Mem) :=
  ∀ l, stable l → M l = (p.prog heap).init l

theorem Same.fill (h : p.Same heap M) (a n x : ℕ) : p.Same heap (p.fill M a n x) :=
  fun l hl => (Depot.image_public _ _ _ _ _ (fun hp => private_stable hp hl)).trans (h l hl)

theorem Same.load {sp : Win} {w : ℕ} (h : p.Same heap M)
    (ld : Load ((p.prog heap).env lead) stable (p.prog heap).init sp w a x)
    (inc : ∀ l, stable l → R l) :
    Load ((p.prog heap).env lead) R M sp w a x :=
  ld.transport inc (fun l hl => (h l hl).symm)

theorem vectorSame {e : Env Reg Loc} {w : ℕ} {vs : List ℕ}
    (same : ∀ l, Word.Param l → M l = N l)
    (h : VectorAt e Word.Param N (.sp .param) w a vs) :
    VectorAt e Word.Param M (.sp .param) w a vs := by
  obtain ⟨us,eq,ls,loc,read⟩ := h
  refine ⟨_,eq,_,loc,?_⟩
  clear eq loc
  induction read with
  | nil => exact .nil
  | cons size perm lt mem _ ih =>
    refine .cons size perm lt (fun j l hj => ?_) ih
    rw [same _ (perm l (List.mem_of_getElem? hj)),mem j l hj]

theorem Same.args (h : p.Same heap M) (b : p.Link heap d) :
    p.Args ((p.prog heap).env lead) M := by
  have par : ∀ l, Word.Param l → M l = (p.prog heap).init l := fun l hl => h l (allow l hl)
  have eq := fun l hl => (par l hl).symm
  have r := b.params lead
  exact ⟨r.key.transport (fun _ => id) eq,
    r.draw.transport (fun _ => id) eq,
    r.work.transport (fun _ => id) eq,
    r.coin.transport (fun _ => id) eq,
    r.round.transport (fun _ => id) eq,
    r.n.transport (fun _ => id) eq,
    vectorSame par r.shape,
    r.count.transport (fun _ => id) eq,
    vectorSame par r.dimensions,
    r.width.transport (fun _ => id) eq,
    r.dim.transport (fun _ => id) eq,
    vectorSame par r.exponents,
    r.scale.transport (fun _ => id) eq,
    r.components.transport (fun _ => id) eq,
    r.stride.transport (fun _ => id) eq,
    r.tiles.transport (fun _ => id) eq,
    r.limit.transport (fun _ => id) eq⟩
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

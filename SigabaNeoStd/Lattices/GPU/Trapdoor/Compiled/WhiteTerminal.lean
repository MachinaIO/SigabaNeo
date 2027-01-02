import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhitePhases
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteClear
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCarry

/-! # Terminating paths after filling or abandoning a warp row -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3800000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


variable {cap : ℕ} {report : p.Id → ℕ} {H J : (p.Id → Thread) → Prop}


def Settled (p : Plan) (heap : List Alloc) (cap : ℕ) (report : p.Id → ℕ)
    (k j : ℕ) (M : Mem) (H : (p.Id → Thread) → Prop) :=
  ∃ U : WriteSet, (∀ l, U l → p.workspace k l) ∧ ∃ N : Mem,
    (∀ l, ¬U l → M l = N l) ∧ ∀ y, H y →
      Maximum.Run (p.prog heap) (members k) 1 p.status cap report (p.reads k)
        (fun l => p.remaining k j l ∨ U l) ⟨y,M⟩ N

def Report (p : Plan) (cap : ℕ) (report : p.Id → ℕ) (k value : ℕ) :=
  ∀ t, members k t → report t = contribution t value ∧ report t ≤ cap

def On (k : ℕ) (h : p.Id → Thread → Prop) (y : p.Id → Thread) :=
  ∀ t, members k t → h t (y t)

def Pending (p : Plan) (heap : List Alloc) (k : ℕ) (W : WriteSet)
    (M : Mem) (h : p.Id → Thread → Prop) (y : p.Id → Thread) :=
  LaneSet (p.prog heap) (members k) p.common W ⟨y,M⟩ M h

theorem Settled.map (done : Settled p heap cap report k j M J) (sub : ∀ y, H y → J y) :
    Settled p heap cap report k j M H := by
  obtain ⟨U,u,N,m,h⟩ := done
  exact ⟨U,u,N,m,fun y x => h y (sub y x)⟩

theorem finishRow (hr : Report p cap report k 0) :
    Settled p heap cap report k j M
      (Pending p heap k (p.remaining k j) M (fun _ s => Scalar.Live s Plan.exitPoint)) := by
  refine ⟨blank,fun _ h => h.elim,M,fun _ _ => rfl,fun y ready => ?_⟩
  obtain ⟨wr,d,go⟩ := ready
  simp only [blank,or_false]
  refine Maximum.Run.paths d (fun _ => Plan.remaining_read)
    (fun _ => Plan.remaining_clear) (fun _ => Plan.status_read)
    (fun t ht => (hr t ht).2) ?_
  intro t ht
  obtain ⟨w,l,h⟩ := go t ht
  have e : report t = 0 := by rw [(hr t ht).1]; simp [contribution]
  rw [e]
  have eq : ((p.prog heap).env t).code[w.pc]? = some (none,.exit) := by
    rw [show w.pc = 2684 from h.pc]; rfl
  exact .plain ((l.read (fun _ => Or.inl)).pureEnd (Lane.exit h.safe eq)) ⟨rfl,h.safe⟩

theorem failRow (f : Input p heap tape M) (hk : k < 2*p.blocks)
    (le : j ≤ i) (hi : i < p.need k) (out : p.Filled M k i Round.failed)
    (hr : Report p cap report k 1) :
    Settled p heap cap report k j M
      (Pending p heap k (p.span k j i) M (fun t s => Scalar.Live s (clearStart p k i t))) := by
  refine ⟨blank,fun _ h => h.elim,M,fun _ _ => rfl,fun y ready => ?_⟩
  have head : LaneSet (p.prog heap) (members k) (p.reads k) (p.span k j i) ⟨y,M⟩ M
      (fun t s => Scalar.Live s (clearStart p k i t)) := by
    obtain ⟨wr,d,go⟩ := ready
    refine ⟨wr,d,fun t ht => ?_⟩
    obtain ⟨w,l,h⟩ := go t ht
    exact ⟨w,l.read (fun _ => Or.inl),h⟩
  have eq := Plan.split (p:=p) (k:=k) le
  simp only [blank,or_false]
  rw [← eq]
  refine head.finish (Clear.owners p k i hk) (fun _ h => Plan.disjoint h)
    ?_ ?_ (fun _ => Plan.status_read) (fun t ht => (hr t ht).2) ?_
  · exact fun l h => Plan.remaining_read (Eq.mp (congrFun eq l) h)
  · exact fun l h => Plan.remaining_clear (Eq.mp (congrFun eq l) h)
  · intro t z ht h
    rw [(hr t ht).1]
    exact Clear.fail f ht hi out h (fun _ => Or.inl)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

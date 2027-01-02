import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFetch
import SigabaNeoStd.GPU.PTX.Block.Preserve

/-! # Disjoint output ranges for each lane and ballot -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3800000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


namespace Plan

def span (p : Plan) (k lo hi : ℕ) (l : Loc) :=
  ∃ i, lo ≤ i ∧ i < hi ∧ i < p.need k ∧ cell (k*128+i) l

def Filled (p : Plan) (M : Mem) (k lo : ℕ) (r : Round.Result) :=
  ∀ i, lo ≤ i → i < p.need k → Word.At M 3 (8*(k*128+i)) 8 (r.atSlot i)

theorem same (a : cell i l) (b : cell j l) : i = j := by
  obtain ⟨x,hx,rfl⟩ := a
  obtain ⟨y,hy,e⟩ := b
  have := (Loc.heap.inj e).2
  omega

theorem span_left {lo hi : ℕ} (a : p.span k lo hi l) : p.remaining k lo l := by
  obtain ⟨i,e,_,lt,m⟩ := a
  exact ⟨i,e,lt,m⟩

theorem remaining_clear (a : p.remaining k i l) : ¬p.status.owns l := by
  obtain ⟨j,_,lt,m⟩ := a
  exact p.clear _ (p.before lt).1 _ m

theorem remaining_free (a : p.remaining k i l) : ¬p.common l := by
  obtain ⟨_,_,_,_,_,rfl⟩ := a
  rintro (⟨_,_,e⟩|⟨_,_,e⟩) <;> simp at e

theorem disjoint {lo hi : ℕ} (a : p.span k lo hi l) (b : p.remaining k hi l) : False := by
  obtain ⟨j,_,hj,_,m⟩ := a
  obtain ⟨i,hi,_,n⟩ := b
  have := same m n
  omega

theorem split {lo hi : ℕ} (le : lo ≤ hi) :
    (fun l => p.span k lo hi l ∨ p.remaining k hi l) = p.remaining k lo := by
  ext l
  constructor
  · rintro (a|⟨i,hi,m,f⟩)
    · exact span_left a
    · exact ⟨i,le.trans hi,m,f⟩
  · rintro ⟨i,hlo,m,f⟩
    rcases lt_or_ge i hi with e|e
    · exact .inl ⟨i,hlo,e,m,f⟩
    · exact .inr ⟨i,e,m,f⟩

theorem complete {lo hi : ℕ} (le : p.need k ≤ hi) :
    p.span k lo hi = p.remaining k lo := by
  ext l
  exact ⟨span_left,fun ⟨i,hi,lt,m⟩ => ⟨i,hi,lt.trans_le le,lt,m⟩⟩

theorem store {b val : ℕ} (f : Input p heap tape M)
    (u : p.Id) (hi : i < p.s.coords) (eq : b = p.draw+8*i) (mem : Word.At N 3 (8*i) 8 val) :
    Store ((p.prog heap).env u) N (.sp .global) 8 (disp b) val (cell i) := by
  have ht := f.regions.output.lt f.placed (by decide) hi
  rw [eq,disp_eq ht]
  have loc := f.regions.output.locate f.adm ordinary u.1 u.2 (by decide) hi
  rw [Nat.zero_add] at loc
  refine Store.of_map loc (fun x y ex => Nat.add_left_cancel (Loc.heap.inj ex).2)
    (fun _ => Iff.rfl) ?_
  rw [Nat.mod_eq_of_lt mem.1]
  exact mem.2

end Plan

namespace Round

def writes (a : Round p) (u : p.Id) (l : Loc) :=
  a.accept (lane u) = true ∧ a.slot (lane u) < p.need a.row ∧
    Plan.cell (a.row*128+a.slot (lane u)) l

def savedCells (a : Round p) := p.span a.row a.made a.count

theorem owners (hk : a.row < 2*p.blocks) :
    Owners (members a.row) a.savedCells a.writes := by
  constructor
  · intro l
    constructor
    · rintro ⟨i,hm,hc,lt,c⟩
      have h : i-a.made < rank a.accept 32 := by unfold count slot at hc; omega
      obtain ⟨j,hj,acc,e⟩ := exists_rank_eq h
      obtain ⟨u,hu,rfl⟩ := obtain_lane hk hj
      have eq : a.slot (lane u) = i := by unfold slot; omega
      exact ⟨u,hu,acc,eq.symm ▸ lt,by rw [eq]; exact c⟩
    · rintro ⟨u,_,acc,lt,c⟩
      exact ⟨_,Nat.le_add_right _ _,Nat.add_lt_add_left (rank_lt_rank acc (lane_lt u)) _,lt,c⟩
  · rintro t u ht hu l ⟨x,_,m⟩ ⟨y,_,n⟩
    have e := Nat.add_left_cancel (Plan.same m n)
    exact unique (ht.trans hu.symm) (rank_injective x y (Nat.add_left_cancel e))

theorem filled_next (out : p.Filled M a.row a.made (a.put r)) :
    p.Filled M a.row a.count r := by
  intro i hi lt
  have le : a.made ≤ a.count := Nat.le_add_right ..
  have h := out i (le.trans hi) lt
  simpa only [put,ite_eq_right (not_lt.mpr hi)] using h

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

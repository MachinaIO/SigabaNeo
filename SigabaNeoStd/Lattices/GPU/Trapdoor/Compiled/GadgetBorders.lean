import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetClear
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResidue

/-! # Disjoint residue planes, result coordinates and status bytes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Stride

set_option maxRecDepth 42000
set_option maxHeartbeats 7000000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

variable {r b' d : ℕ}

/-- The ordinary stores for a single digit, including the one or two
auxiliary residues used for the last convolution. -/
def writes (p : Plan) (k j : ℕ) (l : Loc) :=
  p.column k j l ∨ ∃ d < p.s.corrections, p.residue k j d l

def regionOf (p : Plan) (k : ℕ) (l : Loc) := ∃ j < p.digits, p.writes k j l
def reading (p : Plan) (k : ℕ) (l : Loc) := p.common l ∨ p.columns k l

theorem columns_sub (h : p.columns k l) : p.regionOf k l :=
  let ⟨j,hj,w⟩ := h
  ⟨j,hj,.inl w⟩

theorem span (p : Plan) : p.s.cells ≤ p.s.stride*p.s.n := by
  unfold cells
  apply Nat.mul_le_mul_right
  have : p.s.width ≤ planes*p.s.width := by unfold planes;omega
  exact this.trans (le_max_left ..)

theorem right_eq (p : Plan) (d : ℕ) :
    p.right d = p.s.drawBytes+4*((2+d)*(p.s.stride*p.s.n)) := by
  simp only [right,Shape.right,Shape.left,Nat.mul_assoc]

theorem pairwise (h : p.Valid) (hk : k < p.s.n) (hr : r < p.s.n)
    (hi : i < p.digits) (hj : j < p.digits)
    (left : p.residue k i b' l) (right : p.residue r j d l) : k = r ∧ i = j ∧ b' = d := by
  obtain ⟨m,hm,rfl⟩ := left
  obtain ⟨n,hn,e⟩ := right
  have eq := (Loc.heap.inj e).2
  rw [right_eq,right_eq] at eq
  have li := (h.tile hk hi).1.trans_le p.span
  have lj := (h.tile hr hj).1.trans_le p.span
  have rev := Coordinates.split_eq li lj (i:=2+b') (j:=2+d)
  rw [Nat.mul_comm (p.s.stride*p.s.n),Nat.mul_comm (p.s.stride*p.s.n)] at rev
  obtain ⟨a,b⟩ := rev (by omega)
  unfold cell at b
  have f := Coordinates.split_eq hk hr (i:=p.first+i) (j:=p.first+j)
  rw [Nat.mul_comm p.s.n,Nat.mul_comm p.s.n] at f
  obtain ⟨c,v⟩ := f b
  exact ⟨v,by omega,by omega⟩

theorem different (a : p.column k i l) (w : p.residue r j d l) : False := by
  obtain ⟨_,_,rfl⟩ := a
  obtain ⟨_,_,e⟩ := w
  cases e

theorem exclusive (h : p.Valid) (hk : k < p.s.n) (hr : r < p.s.n)
    (hi : i < p.digits) (hj : j < p.digits)
    (left : p.writes k i l) (right : p.writes r j l) : k = r ∧ i = j := by
  rcases left with a|⟨_,_,a⟩ <;> rcases right with b|⟨_,_,b⟩
  · exact adjacent hk hr a b
  · exact False.elim (different a b)
  · exact False.elim (different b a)
  obtain ⟨e,f,_⟩ := pairwise h hk hr hi hj a b
  exact ⟨e,f⟩

theorem outside_draw (a : p.residue k i d l) : ¬p.common l := by
  obtain ⟨j,_,rfl⟩ := a
  rintro (⟨_,_,e⟩|⟨_,lt,e⟩|⟨_,e⟩|⟨_,e⟩)
  · cases e
  · have := (Loc.heap.inj e).2
    unfold right at this
    omega
  all_goals cases e

theorem disjoint (a : p.writes k i l) : ¬p.common l := by
  rcases a with a|⟨_,_,a⟩
  · exact apart a
  exact outside_draw a

theorem clearOfLocal (a : p.regionOf k l) : ¬Depot.Private l := by
  obtain ⟨_,_,h⟩ := a
  rcases h with ⟨_,_,e⟩|⟨_,_,_,_,e⟩ <;> exact fun c => c.alloc _ _ e

theorem clearOfStatus (h : p.Valid) (hk : k < p.s.n)
    (a : p.regionOf k l) : ¬p.status.owns l := by
  intro e
  obtain ⟨j,hj,w⟩ := a
  obtain ⟨m,hm,rfl⟩ := (Word.target_owns _).mp e
  rcases w with ⟨n,hn,eq⟩|⟨_,_,_,_,eq⟩
  · have := (Loc.heap.inj eq).2
    have lt := (h.tile hk hj).2
    unfold outStatus at this
    omega
  cases eq

theorem independent (h : p.Valid) (hk : k < p.s.n) :
    Independent p.digits p.common (p.column k) (p.writes k) := by
  refine ⟨fun _ _ _ => disjoint,?_⟩
  intro a ha b hb l x y
  exact (exclusive h hk hk ha hb x (y.elim Or.inl id)).2

theorem columns_eq (p : Plan) (k : ℕ) :
    reads p.common (p.column k) p.digits 1 0 = p.reading k := by
  funext l;simp only [reads,reading,columns,stripe,Nat.one_mul,Nat.zero_add]

theorem writes_eq (p : Plan) (k : ℕ) :
    stripe (p.writes k) p.digits 1 0 = p.regionOf k := by
  funext l;simp only [stripe,regionOf,Nat.one_mul,Nat.zero_add]

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

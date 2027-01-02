import SigabaNeoStd.Lattices.GPU.Runtime.NttArgs
import SigabaNeoStd.Lattices.GPU.Runtime.NttPass
import SigabaNeoStd.Lattices.GPU.Runtime.Permutation
import SigabaNeoStd.GPU.PTX.Block.Paint

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3900000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

/-! Each CTA owns the rows whose indices have its residue modulo the
grid size. A phase may paint one row without changing any other row. -/
variable {l : Loc} {c : v.BlockId} {f : ℕ → ℕ}

namespace Input
variable (v : Input)
def cell (p i : ℕ) := bytes 6 (v.s.width*v.index p i) v.s.width
def row (p : ℕ) (l : Loc) := ∃ i < v.n, v.cell p i l
def Active (c : v.BlockId) (p : ℕ) := p < v.rows ∧ p%v.call.blocks = c.val
def writes (c : v.BlockId) (l : Loc) := ∃ p, v.Active c p ∧ v.row p l
def paint (M : Mem) (p : ℕ) (f : ℕ → ℕ) :=
  Word.paint M 6 (v.s.width*(p*v.n)) v.s.width (fun i => decide (i < v.n)) f
def holdsRow (M : Mem) (p : ℕ) (f : ℕ → ℕ) :=
  ∀ i < v.n, Word.At M 6 (v.s.width*v.index p i) v.s.width (f i)
def put (M : Mem) (p i x : ℕ) := Word.put M 6 (v.s.width*v.index p i) v.s.width x
def pair (p j i : ℕ) (l : Loc) := ∃ side, v.cell p (v.pos j i side) l
end Input

theorem cell_free (a : v.cell p i l) : ¬ro 1 l := by
  obtain ⟨_,_,rfl⟩ := a
  intro e;cases e

theorem cell_unique (hi : i < v.n) (hj : j < v.n) (a : v.cell p i l) (b : v.cell k j l) :
    p = k ∧ i = j := by
  have e : p*v.n+i = k*v.n+j := bytes.unique a b
  exact ⟨by rw [← Coord.packedDiv p hi,e,Coord.packedDiv _ hj],
    by rw [← Coord.packedMod p hi,e,Coord.packedMod _ hj]⟩

theorem row_unique (a : v.row p l) (b : v.row k l) : p = k := by
  obtain ⟨_,hi,a⟩ := a
  obtain ⟨_,hj,b⟩ := b
  exact (cell_unique hi hj a b).1

theorem row_free (a : v.row p l) : ¬ro 1 l :=
  a.elim fun _ h => cell_free h.2

theorem paint_at (M : Mem) (hi : i < v.n) (a : v.cell p i l) :
    v.put M p i (f i) l = v.paint M p f l := by
  unfold Input.put Input.index
  rw [mul_add]
  apply Word.paint_eq (i:=i) (decide_eq_true hi)
  rw [← mul_add];exact a

theorem painted (M : Mem) (p : ℕ) (b : ∀ i, f i < 2^(8*v.s.width)) :
    v.holdsRow (v.paint M p f) p f := by
  intro i hi
  refine ⟨b i,fun j hj => ?_⟩
  rw [← paint_at M hi (p:=p) (f:=f) ⟨j,hj,rfl⟩]
  exact Word.hit _ _ _ _ _ hj

theorem outside (h : Valid v) (free : ¬v.row p l) :
    v.paint M p f l = M l := by
  apply Word.paint_miss _ _ h.width
  intro i hi a
  rw [← mul_add] at a
  exact free ⟨i,of_decide_eq_true hi,a⟩

theorem purePaint (h : Valid v) (p : ℕ) (f : ℕ → ℕ) (r : Accesses N M (ro 1)) :
    Accesses N (v.paint M p f) (ro 1) := by
  refine ⟨fun _ => id,fun l hl => ?_⟩
  rw [outside h (fun hit => row_free hit hl),r.eq l hl]

theorem disjointCells (v : Input) (p : ℕ) :
    Stride.Independent v.n (ro 1) (v.cell p) (v.cell p) :=
  ⟨fun _ _ _ => cell_free,fun _ hi _ hj _ a b => (cell_unique hi hj a (or_self_iff.mp b)).2⟩

theorem disjointPairs (h : Valid v) (p : ℕ) (hj : j < v.n.log2) :
    Stride.Independent (v.n/2) (ro 1) (v.pair p j) (v.pair p j) := by
  constructor
  · rintro _ _ l ⟨_,a⟩;exact cell_free a
  · rintro _ hi _ hk l ⟨a,h₁⟩ h₂
    obtain ⟨b,h₂⟩ := or_self_iff.mp h₂
    exact (Pairing.injective (h.split hj).pos
      (cell_unique ((h.split hj).inside hi a) ((h.split hj).inside hk b) h₁ h₂).2).1

theorem coversPairs (h : Valid v) (p : ℕ) (hj : j < v.n.log2) (l : Loc) :
    v.row p l ↔ ∃ i < v.n/2, v.pair p j i l := by
  have r := h.split hj
  constructor
  · rintro ⟨i,hi,a⟩
    exact ⟨_,r.owner_lt hi,second (v.gap j) i,by rwa [Input.pos,Pairing.both _ _ r.pos]⟩
  · rintro ⟨i,hi,b,a⟩
    exact ⟨_,r.inside hi b,a⟩

end SigabaNeo.Lattices.GPU.Runtime.Ntt

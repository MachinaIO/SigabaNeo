import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region
import SigabaNeoStd.GPU.PTX.Block.Coordinates
import SigabaNeoStd.GPU.PTX.Block.PairStore
import SigabaNeoStd.GPU.PTX.Block.Scatter
import SigabaNeoStd.GPU.PTX.Block.Preserve

/-! # Disjoint intervals of consecutive words in resident allocations -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


structure Span where
  slot : ℕ
  start : ℕ
  deriving DecidableEq

namespace Span

def cell (u : Span) (w i : ℕ) := bytes u.slot (u.start+w*i) w
def region (u : Span) (w n : ℕ) (l : Loc) := ∃ i < n, u.cell w i l
def holds (u : Span) (M : Mem) (w n : ℕ) := ArrayAt M u.slot u.start w n
def paint (u : Span) (M : Mem) (w n : ℕ) := Word.paint M u.slot u.start w (fun i => decide (i<n))
def edit (u : Span) (w : ℕ) (v : ℕ → ℕ) (i : ℕ) : Word.Edit := ⟨u.slot,u.start+w*i,w,v i⟩
def edits (u : Span) (w n : ℕ) (v : ℕ → ℕ) := (List.range n).map (u.edit w v)

variable {u : Span} {i j w n : ℕ} {l : Loc} {M N : Mem} {f : ℕ → ℕ}

theorem unique (a : u.cell w i l) (b : u.cell w j l) : i = j := by
  obtain ⟨x,hx,rfl⟩ := a
  obtain ⟨y,hy,e⟩ := b
  have eq := (Loc.heap.inj e).2
  rw [Nat.add_assoc,Nat.add_assoc] at eq
  exact (Coordinates.split_eq hx hy (Nat.add_left_cancel eq)).1

theorem notParam (a : u.region w n l) : ¬Word.Param l := by
  obtain ⟨_,_,_,_,rfl⟩ := a
  rintro ⟨_,_,e⟩
  cases e

theorem bounds (a : u.region w n l) : ∃ j < w*n, l = .heap u.slot (u.start+j) := by
  obtain ⟨i,hi,k,hk,rfl⟩ := a
  exact ⟨w*i+k,Coordinates.bound hk hi,by rw [Nat.add_assoc]⟩

theorem holds.agree (d : u.holds M w n f) (eq : ∀ l, u.region w n l → M l = N l) :
    u.holds N w n f := fun i hi => (d i hi).agree (fun l h => eq l ⟨i,hi,h⟩)

theorem painted (lim : ∀ i < n, f i < 2^(8*w)) : u.holds (u.paint M w n f) w n f :=
  fun i hi => Word.atPaint (select:=fun i => decide (i<n)) (decide_eq_true hi) (lim i hi)

theorem outside (hw : 0 < w) (miss : ¬u.region w n l) : u.paint M w n f l = M l :=
  Word.paint_miss l (fun i h a => miss ⟨i,of_decide_eq_true h,a⟩) hw

theorem touches : Word.touches (u.edits w n f) l ↔ u.region w n l := by
  constructor
  · rintro ⟨e,he,a⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact ⟨i,List.mem_range.mp hi,a⟩
  · rintro ⟨i,hi,a⟩
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,a⟩

theorem scatter {k : ℕ} {a : ℕ → Span} {v : ℕ → ℕ → ℕ} {w n : ℕ → ℕ}
    (hi : i < k) (lim : ∀ j < n i, v i j < 2^(8*w i))
    (free : ∀ j < k, ∀ l, (a i).region (w i) (n i) l → (a j).region (w j) (n j) l → i = j) :
    (a i).holds (Word.scatter M k (fun j => (a j).edits (w j) (n j) (v j))) (w i) (n i) (v i) := by
  intro r hr
  refine Word.scatter_at (e:=(a i).edit (w i) (v i) r) hi
    (List.mem_map.mpr ⟨r,List.mem_range.mpr hr,rfl⟩) (lim r hr) ?_
  intro j hj e he l z y
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
  obtain rfl := free j hj l ⟨_,hr,z⟩ ⟨s,List.mem_range.mp hs,y⟩
  obtain rfl := unique (u:=a i) (w:=w i) (i:=r) (j:=s) z y
  exact ⟨rfl,rfl⟩

end Span
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

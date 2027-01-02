import SigabaNeoStd.GPU.PTX.Block.Quotient
import SigabaNeoStd.GPU.PTX.Block.Scatter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Recovery
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ShapeFields

/-! # Layout of split polynomial coefficients in the two scratch fields -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

open PtxSym PtxSym.Block PtxSym.Block.Scalar.IntOp Lachesis Lachesis.Front

namespace Plane

/-- Interleaving is by polynomial. The coefficient within a polynomial
keeps the same position in each plane. -/
def cell (n count i d : ℕ) := i/n*(count*n)+i%n+d*n

variable {n count i j d e dim : ℕ}

theorem cell_eq (n count i d : ℕ) : cell n count i d = n*(count*(i/n)+d)+i%n := by
  unfold cell
  ring

theorem cell_lt (hn : 0 < n) (hi : i < dim*n) (hd : d < count) :
    cell n count i d < count*dim*n := by
  rw [cell_eq,Nat.mul_comm (count*dim)]
  exact Coordinates.bound (Nat.mod_lt _ hn) (Coordinates.bound hd ((Nat.div_lt_iff_lt_mul hn).mpr hi))

theorem unique (hn : 0 < n) (hd : d < count) (he : e < count)
    (eq : cell n count i d = cell n count j e) : i = j ∧ d = e := by
  rw [cell_eq,cell_eq] at eq
  obtain ⟨a,b⟩ := Coordinates.split_eq (Nat.mod_lt i hn) (Nat.mod_lt j hn) eq
  obtain ⟨c,f⟩ := Coordinates.split_eq hd he a
  exact ⟨by rw [← Nat.div_add_mod i n,c,b,Nat.div_add_mod],f⟩

theorem single (n i : ℕ) : cell n 1 i 0 = i := by
  rw [cell_eq,Nat.one_mul,Nat.add_zero,Nat.div_add_mod]

theorem next (n count i : ℕ) : cell n count i 1 = cell n count i 0+n := by
  simp [cell]

theorem first (n count i : ℕ) : cell n count i 0 = i/n*(count*n)+i%n := by simp [cell]

open Shape

def prime (z : Bool) := if z then aux else main
def start (s : Shape) (z : Bool) := if z then s.drawBytes+4*(s.stride*s.n) else s.drawBytes

theorem overlap {s : Shape} {i j d e count dim : ℕ} {z y : Bool} {l : Loc}
    (h : s.Valid) (space : count*dim ≤ s.stride)
    (hi : i < dim*s.n) (hd : d < count) (hj : j < dim*s.n) (he : e < count)
    (a : bytes 3 (start s z+4*cell s.n count i d) 4 l)
    (b : bytes 3 (start s y+4*cell s.n count j e) 4 l) :
    i = j ∧ d = e ∧ z = y := by
  obtain ⟨r,hr,rfl⟩ := a
  obtain ⟨t,ht,eq⟩ := b
  have eq' := (Loc.heap.inj eq).2
  have ai := (cell_lt h.n_pos hi hd).trans_le (Nat.mul_le_mul_right _ space)
  have aj := (cell_lt h.n_pos hj he).trans_le (Nat.mul_le_mul_right _ space)
  simp only [start] at eq'
  have yz : z = y := by
    cases z <;> cases y <;> simp only [ite_true,Bool.false_eq_true,ite_false] at eq' <;> first | rfl | omega
  subst y
  obtain ⟨rfl,rfl⟩ := unique h.n_pos hd he
    (show cell s.n count i d = cell s.n count j e by omega)
  exact ⟨rfl,rfl,rfl⟩

end Plane

namespace Lift

open Plane Shape
variable {s : Shape} {i j d e : ℕ} {z y : Bool} {x : ℕ → ℕ}

def part (s : Shape) (v d : ℕ) (z : Bool) :=
  if s.components = 1 then corrected (prime z) v
  else if d = 0 then v%2^s.scale%prime z
  else corrected (prime z) (ofInt 64 (toInt 64 v / 2^s.scale))

def edit (s : Shape) (x : ℕ → ℕ) (i d : ℕ) (z : Bool) : Word.Edit :=
  ⟨3,start s z+4*cell s.n s.components i d,4,part s (x i) d z⟩

def edits (s : Shape) (x : ℕ → ℕ) (i : ℕ) : List Word.Edit :=
  let a := edit s x i
  if s.components = 1 then [a 0 false,a 0 true]
  else [a 0 false,a 0 true,a 1 false,a 1 true]

theorem part_lt (s : Shape) (v d : ℕ) (z : Bool) : part s v d z < 2^32 := by
  have hp : 0 < prime z ∧ prime z < 2^32 := by cases z <;> decide
  have h (a : ℕ) : corrected (prime z) a < 2^32 := by
    dsimp only [corrected]
    split
    · exact Nat.mod_lt _ (by decide)
    · exact Nat.mod_lt _ (by decide)
  unfold part
  split
  · apply h
  split
  · exact (Nat.mod_lt _ hp.1).trans hp.2
  · apply h

theorem mem {a : Word.Edit} :
    a ∈ edits s x i ↔ ∃ d < s.components, ∃ z, a = edit s x i d z := by
  have := s.components_range
  unfold edits
  constructor
  · split
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl) <;> exact ⟨0,by omega,_,rfl⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,by omega,false,rfl⟩
      · exact ⟨0,by omega,true,rfl⟩
      · exact ⟨1,by omega,false,rfl⟩
      · exact ⟨1,by omega,true,rfl⟩
  · rintro ⟨d,hd,z,rfl⟩
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl|rfl <;> cases z <;> split <;> first | omega | simp

theorem lt_stride (h : s.Valid) (hi : i < s.coords) (hd : d < s.components) :
    cell s.n s.components i d < s.stride*s.n :=
  (cell_lt h.n_pos (dim:=s.dim) hi hd).trans_le (Nat.mul_le_mul_right _ (le_max_right ..))

theorem overlap {l : Loc} (h : s.Valid)
    (hi : i < s.coords) (hd : d < s.components)
    (hj : j < s.coords) (he : e < s.components)
    (a : (edit s x i d z).covers l) (b : (edit s x j e y).covers l) :
    i = j ∧ d = e ∧ z = y := by
  exact Plane.overlap (dim:=s.dim) h (le_max_right ..) hi hd hj he a b

theorem disjoint (h : s.Valid) (hi : i < s.coords) (hj : j < s.coords) (l : Loc)
    (left : Word.touches (edits s x i) l) (right : Word.touches (edits s x j) l) : i = j := by
  obtain ⟨a,ha,u⟩ := left
  obtain ⟨b,hb,v⟩ := right
  obtain ⟨d,hd,z,rfl⟩ := mem.mp ha
  obtain ⟨e,he,y,rfl⟩ := mem.mp hb
  exact (overlap h hi hd hj he u v).1

theorem after {M : Mem} (h : s.Valid) (hi : i < s.coords) (hd : d < s.components)
    (z : Bool) : Word.At (Word.scatter M s.coords (edits s x)) 3
      (start s z+4*cell s.n s.components i d) 4 (part s (x i) d z) := by
  refine Word.scatter_at (e:=edit s x i d z) hi (mem.mpr ⟨d,hd,z,rfl⟩)
    (part_lt ..) ?_
  intro j hj a ha l left right
  obtain ⟨e,he,y,rfl⟩ := mem.mp ha
  obtain ⟨rfl,rfl,rfl⟩ := overlap h hi hd hj he left right
  exact ⟨rfl,rfl⟩

end Lift
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

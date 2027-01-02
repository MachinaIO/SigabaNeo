import SigabaNeoStd.Lattices.GPU.Trapdoor.Bounds
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Rows
import SigabaNeoStd.GPU.PTX.Block.Quotient
import SigabaNeoStd.GPU.PTX.Block.Predicates
import SigabaNeoStd.GPU.PTX.Block.PairRead

/-! # Flat indexing of the gadget columns -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cell

open PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open Lachesis Lachesis.Front Rows

abbrev Threads (s : Shape) := Rows.Threads s.cells 1

variable {s : Shape} {i : ℕ}

def lane (u : Threads s) :=
  (wide (pos (dims s.cells 1) u.1).1 256 + extend (u.2.val%256))%2^64

def extent (s : Shape) := wide s.n s.width

def guard (u : Threads s) := taken (bit (Cmp.ge.on 64 false (lane u) (extent s)))

theorem lane_lt (h : s.Valid) (u : Threads s) : x u < 2^64 := by
  have := x_lt h.cells_range.1 u
  have := h.cells_range
  omega

theorem lane_eq (h : s.Valid) (u : Threads s) : lane u = x u := by
  have ht : (pos (dims s.cells 1) u.1).1 < Launch.blocks s.cells :=
    Nat.mod_lt _ (by have := h.cells_range; change 0 < Launch.blocks s.cells; unfold Launch.blocks; omega)
  have := h.cells_range
  unfold Launch.blocks at ht
  rw [lane,wide_eq (by omega) (by decide),extend_eq (by have := u.2.isLt; omega)]
  exact Nat.mod_eq_of_lt (lane_lt h u)

theorem guard_eq (h : s.Valid) (u : Threads s) :
    guard u = decide (s.cells ≤ x u) := by
  have n := h.n_le
  have w := h.width_le
  have c := h.cells_range
  rw [guard,lane_eq h,extent,wide_eq (by omega) (by omega),Nat.mul_comm s.n]
  exact ge (lane_lt h u) (by unfold Shape.cells at c; omega)

theorem index_eq (u : Threads s) (hu : x u < s.cells) : index u = x u := by
  have hy : y u = 0 := by have := y_lt (by decide : 0 < 1) u; omega
  rw [index,ite_eq_left hu,hy,Nat.mul_zero,Nat.zero_add]

theorem cover (h : s.Valid) (hi : i < s.cells) : ∃ u : Threads s, x u = i := by
  obtain ⟨u,eq⟩ := Rows.cover (r:=1) h.cells_range.1 (by simpa using hi : i < s.cells*1)
  exact ⟨u,(index_eq u ((Rows.active (by decide) u).mp (by rw [eq]; simpa using hi))).symm.trans eq⟩

theorem unique (u v : Threads s) (eq : x u = x v) : u = v := by
  have ht (w : Threads s) : x w = w.1.val*256+w.2.val := by
    have ha : w.1.val < Launch.blocks s.cells := by
      simpa [Lachesis.PTX.vol,dims] using w.1.isLt
    change w.1.val%Launch.blocks s.cells*256+w.2.val%256 = _
    rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt w.2.isLt]
  rw [ht,ht] at eq
  have := u.2.isLt
  have := v.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem column_lt (h : s.Valid) (hi : i < s.cells) : i/s.n < s.width :=
  (Nat.div_lt_iff_lt_mul h.n_pos).mpr hi

theorem column_fits (h : s.Valid) (hi : i < s.cells) : i/s.n < 2^32 := by
  have := column_lt h hi
  have := h.width_le
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cell

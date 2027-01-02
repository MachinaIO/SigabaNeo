import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVFrame
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SumWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Partials
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Plane
import SigabaNeoStd.GPU.PTX.Block.PairStore

/-! # Runtime coefficient, component and tile coordinates -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

abbrev count (s : Shape) := s.tiles*1*1
abbrev Lanes (s : Shape) := CTA (count s)

def index (c k : ℕ) := c*256+k
def active (s : Shape) (c k : ℕ) := if index c k < s.cells then index c k else 0

def cell (s : Shape) (i j : ℕ) := Plane.cell s.n s.components i j

def coeff (s : Shape) (f g : ℕ → ℕ) (i j : ℕ) :=
  Recovery.recover (f (cell s i j)) (g (cell s i j))

def highCoeff (s : Shape) (f g : ℕ → ℕ) (i : ℕ) :=
  if s.components = 1 then 0 else coeff s f g i 1

def sample (s : Shape) (f g : ℕ → ℕ) (i : ℕ) : ℤ :=
  coeff s f g i 0 + highCoeff s f g i * 2^s.scale

def low (s : Shape) (f g : ℕ → ℕ) (c k : ℕ) :=
  if index c k < s.cells then coeff s f g (index c k) 0 else 0

def high (s : Shape) (f g : ℕ → ℕ) (c k : ℕ) :=
  if index c k < s.cells then highCoeff s f g (index c k) else 0

def sq (a : ℕ → ℤ) (k : ℕ) := a k*a k
def cross (a b : ℕ → ℤ) (k : ℕ) := 2*(a k*b k)

def plane (s : Shape) (l : ℕ) := s.drawBytes+s.right l
def width (s : Shape) := s.stride*s.n

structure Layout (s : Shape) (src dst : ℕ) (heap : List Alloc) : Prop where
  vec : Region heap 3 s.v 16 s.cells (src+s.v)
  part : Buffer s dst heap
  right : ∀ l < 2, Region heap 3 (plane s l) 4 (width s) (dst+s.right l)

def input (s : Shape) (l : Loc) :=
  Word.Param l ∨ bytes 3 (plane s 0) (4*width s) l ∨ bytes 3 (plane s 1) (4*width s) l

structure Data (s : Shape) (M : Mem) (f g : ℕ → ℕ) : Prop where
  first : ArrayAt M 3 (plane s 0) 4 (width s) f
  second : ArrayAt M 3 (plane s 1) 4 (width s) g

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}

theorem n32 (h : s.Valid) : s.n < 2^32 := by have := h.n_le; omega
theorem w32 (h : s.Valid) : s.width < 2^32 := by have := h.width_le; omega
theorem j32 (s : Shape) : s.components < 2^32 := by have := s.components_range; omega

theorem tile_lt (c : Fin (count s)) : c.val < s.tiles := by simpa [count] using c.isLt
theorem tile64 (h : s.Valid) (c : Fin (count s)) : c.val < 2^64 := by
  have := tile_lt c; have := h.tiles_range; omega
theorem index_lt (h : s.Valid) (t : Lanes s) : index t.1 t.2 < 2^64 := by
  have := tile_lt t.1; have := h.tiles_range; unfold index; omega
theorem active_lt (h : s.Valid) (t : Lanes s) : active s t.1 t.2 < s.cells := by
  unfold active
  split
  · assumption
  · exact h.cells_range.1

theorem unique (t u : Lanes s) (he : index t.1 t.2 = index u.1 u.2) : t = u := by
  unfold index at he
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem cover (hi : i < s.cells) : ∃ t : Lanes s, i = index t.1 t.2 := by
  have hc : i/256 < count s := by simp only [count,Nat.mul_one,Shape.tiles]; omega
  exact ⟨(⟨_,hc⟩,⟨i%256,Nat.mod_lt _ (by decide)⟩),by
    change i = i/256*256+i%256
    omega⟩

theorem cell_lt (h : s.Valid) (hi : i < s.cells) (hj : j < s.components) :
    cell s i j < width s := by
  have le : s.width*s.n ≤ s.coords :=
    Nat.mul_le_mul_right _ (show s.width ≤ s.dim by unfold Shape.dim; omega)
  exact Lift.lt_stride h (hi.trans_le le) hj

theorem width_lt (h : s.Valid) : 16*width s < 2^64 := by
  have := h.workSize
  unfold width
  rw [Nat.mul_assoc 2 s.stride] at this
  omega

theorem ptrs (h : s.Valid) (placed : Placed heap) (layout : Layout s src dst heap) :
    src < 2^64 ∧ dst < 2^64 := by
  have := layout.vec.lt placed (by decide) h.cells_range.1
  have := layout.part.bounds placed (show 0 < planes*s.tiles from Nat.mul_pos (by decide) h.tiles_range.1)
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformAddress

/-! # Addresses of the two Gram planes and the row acceptance record -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

open Uniform.Args (wideOffset wideOffset_eq)

def rowBase (s : Shape) (key : ℕ) := (wideOffset s + key)%2^64

def col (s : Shape) (c d : ℕ) :=
  (((extend s.width*c)%2^64*extend s.n)%2^64+d)%2^64

def secondAddr (s : Shape) (key u : ℕ) :=
  let a := (((wide s.dim s.n*s.count)%2^64) <<< 3)%2^64
  let b := (wide s.m 2 + extend s.width)%2^64
  let c := (((wide s.width s.n*b)%2^64) <<< 2)%2^64
  (((rowBase s key+a)%2^64+c)%2^64+(u <<< 2)%2^64)%2^64

def firstAddr (s : Shape) (r u : ℕ) :=
  let a := ((extend s.n*extend s.dim)%2^64*s.count)%2^64
  let b := ((extend s.n*extend s.width)%2^64*extend s.m)%2^64
  ((r+((((b+a)%2^64) <<< 3)%2^64))%2^64+u)%2^64

def limitOffset (s : Shape) :=
  let a := (wide s.n s.dim*s.count)%2^64
  let b := (wide s.n s.width*s.dim)%2^64
  (((b+a)%2^64) <<< 3)%2^64

variable {s : Shape} {key c k j i : ℕ} {heap : List Alloc}

theorem n32 (h : s.Valid) : s.n < 2^32 := by have := h.n_le; omega
theorem w32 (h : s.Valid) : s.width < 2^32 := by have := h.width_le; omega

theorem rowBase_eq (h : s.Valid) (placed : Placed heap) (buf : Key s key heap) :
    rowBase s key = key+s.row := by
  have := buf.bound.end_le placed
  unfold Shape.bound at this
  rw [rowBase,wideOffset_eq h,Nat.add_comm,Nat.mod_eq_of_lt (by omega)]

theorem pos_lt (h : s.Valid) (hi : i < span s) : 4*i < 2^64 := by
  have := Nat.mul_le_mul h.cells_range.2 h.width_le
  unfold span at hi
  omega

theorem col_eq (h : s.Valid) (hi : pos s c k j < span s) :
    col s c (step k j) = pos s c k j := by
  simp only [col,extend_eq (n32 h),extend_eq (w32 h),Nat.mod_add_mod,Nat.mod_mul_mod]
  rw [show s.width*c*s.n+step k j = pos s c k j by unfold pos Shape.cells; ring]
  exact Nat.mod_eq_of_lt (by have := pos_lt h hi; omega)

theorem secondAddr_eq (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (hi : i < span s) : secondAddr s key i = key+s.gram 1+4*i := by
  simp only [secondAddr,rowBase_eq h placed buf,wide_eq h.dim (n32 h),
    wide_eq h.m_range.2 (by decide : 2 < 2^32),extend_eq (w32 h),wide_eq (w32 h) (n32 h),
    Nat.shiftLeft_eq,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mul_mod_mod,Nat.mod_mul_mod]
  rw [show key+s.row+s.dim*s.n*s.count*2^3+s.width*s.n*(s.m*2+s.width)*2^2+i*2^2 =
    key+s.gram 1+4*i by unfold Shape.gram Shape.coords Shape.cells; ring]
  exact Nat.mod_eq_of_lt ((buf.gram 1 (by decide)).lt placed (by decide) hi)

theorem firstAddr_eq (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (hi : i < span s) : firstAddr s (key+s.row) (4*i) = key+s.gram 0+4*i := by
  simp only [firstAddr,extend_eq (n32 h),extend_eq h.dim,extend_eq h.m_range.2,
    extend_eq (w32 h),Nat.shiftLeft_eq,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  rw [show key+s.row+(s.n*s.width*s.m+s.n*s.dim*s.count)*2^3+4*i =
    key+s.gram 0+4*i by unfold Shape.gram Shape.coords Shape.cells; ring]
  exact Nat.mod_eq_of_lt ((buf.gram 0 (by decide)).lt placed (by decide) hi)

theorem limitOffset_eq (h : s.Valid) :
    limitOffset s = 8*(s.coords*s.count+s.cells*s.dim) := by
  simp only [limitOffset,wide_eq (n32 h) h.dim,wide_eq (n32 h) (w32 h),Nat.shiftLeft_eq,
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  rw [show (s.n*s.width*s.dim+s.n*s.dim*s.count)*2^3 =
    8*(s.coords*s.count+s.cells*s.dim) by unfold Shape.coords Shape.cells; ring]
  have := h.keySize
  unfold Shape.keyBytes Shape.bound at this
  exact Nat.mod_eq_of_lt (by omega)

theorem boundAddr (h : s.Valid) (placed : Placed heap) (buf : Key s key heap) :
    (rowBase s key+limitOffset s)%2^64 = key+s.bound := by
  rw [rowBase_eq h placed buf,limitOffset_eq h,Nat.add_assoc,← Shape.bound]
  exact Nat.mod_eq_of_lt (by have := buf.bound.end_le placed; omega)

theorem statusAddr (h : s.Valid) (placed : Placed heap) (buf : Key s key heap) :
    (((key+wideOffset s)%2^64+limitOffset s)%2^64+8)%2^64 = key+s.keyStatus := by
  rw [Nat.add_comm key,show (wideOffset s+key)%2^64 = rowBase s key from rfl,
    boundAddr h placed buf,Nat.add_assoc,← Shape.keyStatus]
  exact Nat.mod_eq_of_lt (by have := buf.status.end_le placed; omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

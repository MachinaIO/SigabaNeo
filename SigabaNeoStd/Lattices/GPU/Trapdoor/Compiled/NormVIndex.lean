import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVArguments
import SigabaNeoStd.GPU.PTX.Block.Quotient

/-! # Thread ownership, remainder width and interleaved coefficient offsets -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def argCell (i r j : ℕ) := (ofInt 64 ((i:ℤ)-r)*extend j%2^64+r)%2^64

def addr0 (s : Shape) (dst : ℕ) :=
  ((((s.stride*extend s.n)%2^64) <<< 3)%2^64+dst)%2^64

def addr1 (s : Shape) (dst : ℕ) :=
  ((s.stride*extend s.n)%2^64*12%2^64+dst)%2^64

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}

theorem allow (l : Loc) (h : Word.Param l) : input s l := Or.inl h

theorem field_lt (h : s.Valid) (hi : i < s.cells) (hj : j < s.components) :
    cell s i j < 2^64 := by
  have := cell_lt h hi hj
  have := width_lt h
  omega

theorem argCell_eq (h : s.Valid) (hi : i < s.cells) :
    argCell i (i%s.n) s.components = cell s i 0 := by
  have lt := field_lt h hi s.components_range.1
  rw [argCell,extend_eq (j32 s),← Int.natCast_sub (Nat.mod_le i _),asNat,
    Nat.mod_mul_mod,Nat.mod_add_mod]
  rw [show i - i%s.n = i/s.n*s.n by have := Nat.div_add_mod i s.n; rw [Nat.mul_comm]; omega]
  rw [show i/s.n*s.n*s.components+i%s.n = cell s i 0 by unfold cell Plane.cell; ring]
  exact Nat.mod_eq_of_lt lt

theorem second_eq (h : s.Valid) (hi : i < s.cells) (hj : s.components ≠ 1) :
    (cell s i 0+extend s.n)%2^64 = cell s i 1 := by
  have c := s.components_range
  rw [extend_eq (n32 h),show cell s i 0+s.n = cell s i 1 by unfold cell Plane.cell; ring]
  exact Nat.mod_eq_of_lt (field_lt h hi (by omega))

theorem pointer (h : s.Valid) (placed : Placed heap) (layout : Layout s src dst heap) :
    addr0 s dst = dst+s.right 0 ∧ addr1 s dst = dst+s.right 1 := by
  have pos : 0 < width s := stride_pos h
  have l0 := (layout.right 0 (by decide)).end_le placed
  have l1 := (layout.right 1 (by decide)).end_le placed
  have p0 : (s.stride*s.n)*2^3+dst = dst+s.right 0 := by unfold Shape.right Shape.left; ring
  have p1 : (s.stride*s.n)*12+dst = dst+s.right 1 := by unfold Shape.right Shape.left; ring
  simp only [addr0,addr1,extend_eq (n32 h),Nat.shiftLeft_eq,Nat.mod_add_mod,Nat.mod_mul_mod,
    p0,p1]
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

theorem index_code (h : s.Valid) (t : Lanes s) :
    (wide (t.1.val%s.tiles) 256+extend (t.2.val%256))%2^64 = index t.1 t.2 := by
  have hc := tile_lt t.1
  rw [Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt t.2.isLt,wide_eq
    (by have := h.tiles_range; omega) (by decide),extend_eq (by omega)]
  exact Nat.mod_eq_of_lt (index_lt h t)

theorem active_code (h : s.Valid) (t : Lanes s) :
    let idx := (wide (t.1.val%s.tiles) 256+extend (t.2.val%256))%2^64
    let d := wide s.width s.n
    (if bit (Cmp.lt.on 64 false idx d) = 0 then 0 else idx) = active s t.1 t.2 := by
  have lim : s.width*s.n < 2^64 := h.cells_range.2.trans_lt (by decide)
  simp only [index_code h,wide_eq (w32 h) (n32 h),bit,Cmp.on,Bool.false_eq_true,ite_false,
    Cmp.test,Nat.mod_eq_of_lt (index_lt h t),Nat.mod_eq_of_lt lim,Int.ofNat_lt,decide_eq_true_eq,
    active,Shape.cells]
  by_cases e : index t.1 t.2 < s.width*s.n <;> simp [e]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

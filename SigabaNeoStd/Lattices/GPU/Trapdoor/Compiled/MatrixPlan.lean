import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Span
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ViewArgs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRawMatrixMul
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBatch
import SigabaNeoStd.Lattices.GPU.Reciprocal
import SigabaNeoStd.GPU.PTX.Block.Stride
import SigabaNeoStd.GPU.PTX.Block.Collect
import SigabaNeoStd.GPU.PTX.Block.Truncate

/-! # Matrix multiplication views and block coordinates -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000


/-- The launch always selects the non-transposing PTX path. Any transpose
or conjugation has already been encoded in the byte strides. -/
structure Plan where
  rows : ℕ
  inner : ℕ
  cols : ℕ
  n : ℕ
  offset : ℕ
  chunk : ℕ
  count : ℕ
  left : ℕ
  right : ℕ
  dst : ℕ
  extra : ℕ
  acc : Bool
  mu : ℕ

namespace Plan

variable (b : Plan)

abbrev tiles := (b.n+63)/64
abbrev blocks := b.tiles*b.chunk*b.count
abbrev Index := Fin b.blocks
abbrev Lanes := Threads b.blocks

def descriptor : Launch Shared :=
  ⟨.product,(b.tiles,b.chunk,b.count),(64,4,1),
    [b.left,b.right,b.dst,b.extra,b.inner,b.cols,b.cols,b.rows,b.n,b.offset,b.acc.toNat,0,b.mu],0⟩
abbrev call (heap : List Alloc) := b.descriptor.native heap
abbrev prog (heap : List Alloc) : Machine b.Lanes := (b.call heap).prog raw_matrix_mul_kernel

def x (c : ℕ) := c%b.tiles
def y (c : ℕ) := c/b.tiles%b.chunk
def z (c : ℕ) := c/(b.tiles*b.chunk)
def poly (c : ℕ) := b.y c + b.offset
def row (c : ℕ) := b.poly c / b.cols
def col (c : ℕ) := b.poly c % b.cols
def start (c : ℕ) := 64*b.x c
def coeff (c i : ℕ) := b.start c+i
def extent (c : ℕ) := min 64 (b.n-b.start c)
def field (c : ℕ) := 48*b.z c
def muBase (c : ℕ) := 3407872+16*b.z c

structure Valid : Prop where
  leftDims : b.rows < 2^32 ∧ b.inner < 2^32
  rightDims : b.cols < 2^32 ∧ 0 < b.cols ∧ 0 < b.inner
  degree : 0 < b.n ∧ b.n < 2^32
  parts : 0 < b.chunk ∧ b.chunk ≤ 65535 ∧ b.count ≤ 16
  range : b.offset+b.chunk ≤ b.rows*b.cols

variable {b}

theorem Valid.tiles_pos (h : b.Valid) : 0 < b.tiles := by have := h.degree; unfold tiles; omega
theorem Valid.x32 (h : b.Valid) (c : b.Index) : b.x c < 2^32 := by
  have := Nat.mod_lt c.val h.tiles_pos
  have := h.degree
  unfold x tiles at *
  omega
theorem Valid.y16 (h : b.Valid) (c : b.Index) : b.y c < 2^16 :=
  (Nat.mod_lt _ h.parts.1).trans_le (by have := h.parts.2.1; omega)
theorem Valid.z16 (h : b.Valid) (c : b.Index) : b.z c < 16 :=
  ((Nat.div_lt_iff_lt_mul (Nat.mul_pos h.tiles_pos h.parts.1)).mpr
    (c.isLt.trans_eq (Nat.mul_comm _ _))).trans_le h.parts.2.2
theorem Valid.coeff64 (h : b.Valid) (c : b.Index) {i : ℕ} (hi : i < 64) :
    b.coeff c i < 2^64 := by have := h.x32 c; unfold coeff start; omega
theorem Valid.poly_lt (h : b.Valid) (c : b.Index) : b.poly c < b.rows*b.cols := by
  have hy : b.y c < b.chunk := Nat.mod_lt _ h.parts.1
  have := h.range
  unfold poly
  omega
theorem Valid.row_lt (h : b.Valid) (c : b.Index) : b.row c < b.rows :=
  (Nat.div_lt_iff_lt_mul h.rightDims.2.1).mpr (h.poly_lt c)
theorem Valid.col_lt (h : b.Valid) (c : b.Index) : b.col c < b.cols :=
  Nat.mod_lt _ h.rightDims.2.1
theorem Valid.poly64 (h : b.Valid) (c : b.Index) : b.poly c < 2^64 :=
  (h.poly_lt c).trans (show b.rows*b.cols < 2^32*2^32 from
    Nat.mul_lt_mul_of_lt_of_lt h.leftDims.1 h.rightDims.1)
theorem Valid.offset64 (h : b.Valid) : b.offset < 2^64 := by
  have := h.range
  have : b.rows*b.cols < 2^32*2^32 :=
    Nat.mul_lt_mul_of_lt_of_lt h.leftDims.1 h.rightDims.1
  omega

theorem active (b : Plan) (c : b.Index) {i : ℕ} (hi : i < 64) :
    b.coeff c i < b.n ↔ i < b.extent c := by unfold coeff extent; omega

end Plan

def localX (a : ℕ) := a%64
def localY (a : ℕ) := a/64

theorem ordinary : Ordinary raw_matrix_mul_kernel := ⟨fun _ => rfl,rfl,rfl⟩

/-- Described literally in bytes. The coefficient stride can encode -4 or
-8, so the final address is taken modulo the 64-bit address space. -/
structure View where
  addr : ℕ
  row : ℕ
  col : ℕ
  inc : ℕ
  w : ℕ
  tag : ℕ
  p : ℕ

namespace View
variable (v : View)

def packed := pack 64 [v.addr,v.row,v.col,v.inc,v.w+2^32*v.tag,v.p]

def ptr (r c i : ℕ) := (v.row*r+v.addr+v.col*c+v.inc*i)%2^64

def Reads (e : Env Reg Loc) (M : Mem) (o : ℕ) :=
  ViewArgs e M o v.addr v.row v.col v.inc v.w v.p

structure Encoded (q z : ℕ) : Prop where
  word : Slice q (48*z) 48 v.packed
  size : v.w = 4 ∨ v.w = 8
  bounds : v.addr < 2^64 ∧ v.row < 2^64 ∧ v.col < 2^64 ∧ v.inc < 2^64 ∧ v.p < 2^64

theorem Encoded.read {v : View} {q z a : ℕ} {e : Env Reg Loc} {M : Mem}
    (h : v.Encoded q z) (hz : z < 16) (win : Word.Window e M a 768 8 q) :
    v.Reads e M (a+48*z) := by
  obtain ⟨w,sz,ha,hr,hc,hs,hp⟩ := h
  exact viewArgs win w (by omega) (by omega) ha hr hc hs (by omega) hp

end View


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

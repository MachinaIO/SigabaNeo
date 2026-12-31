import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixSlice
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixGlobal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixShared
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixOwners

/-!
# Matrix operands and ownership of the raw product launch

The same four arguments cover the products used to generate the key,
evaluate the image, compute the Gram action and lift a correction.
The addend may be the destination itself. Other operands may be views
into the same allocation as long as their byte ranges are separate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Transform

structure Port where
  packed : ℕ
  buf : ℕ → Buffer

structure Job where
  rows : ℕ
  inner : ℕ
  cols : ℕ
  count : ℕ
  acc : Bool
  lhs : View.Op
  rhs : View.Op
  left : Port
  right : Port
  dst : Port
  add : Port
  heap : List Alloc

/-- Logical values in transform order, indexed by limb, row, column and slot. -/
abbrev Cells := ℕ → ℕ → ℕ → ℕ → ℕ

structure Values where
  x : Cells
  y : Cells
  v : Cells

def auxiliary (z : ℕ) := decide (z ≠ 0)
def prime (z : ℕ) := Roots.modulus (auxiliary z)

def Port.view (p : Port) (m n : ℕ) (op : View.Op) (z : ℕ) :=
  Parameters.view (p.buf z).addr m n op

def Port.Valid (p : Port) (heap : List Alloc) (m n count : ℕ) (op : View.Op) :=
  ∀ z < count, (p.buf z).Fits heap (m*n*4096) ∧ ptxHeapBase ≤ (p.buf z).addr ∧
    Packed p.packed z (p.view m n op z)

def Port.Contains (p : Port) (x : Cells) (M : Mem) (m n count : ℕ) (op : View.Op) :=
  ∀ z < count, ∀ i < m, ∀ j < n, ∀ k < 1024, x z i j k < prime z ∧
    (p.buf z).initialized M 4 (index m n op i j k) (x z i j k)

def Port.used (p : Port) (m n z : ℕ) (l : Loc) :=
  ∃ i < m*n*1024, (p.buf z).field 4 i l

namespace Job

abbrev ThreadId (b : Job) := Id b.rows b.cols b.count
abbrev BlockId (b : Job) := Fin (16*(b.rows*b.cols)*b.count)

variable (b : Job)

def config := launch b.rows b.inner b.cols b.count b.acc b.left.packed b.right.packed
  b.dst.packed b.add.packed b.heap

abbrev prog := b.config.prog raw_matrix_mul_kernel

structure Input (v : Values) : Prop where
  admit : b.config.Admits raw_matrix_mul_kernel
  inner_le : b.inner ≤ 196
  cols_pos : 0 < b.cols
  cols_lt : b.cols < 2^32
  rows_lt : b.rows < 2^64
  leftSize : b.rows*b.inner ≤ 2^32
  rightSize : b.inner*b.cols ≤ 2^32
  count_le : b.count ≤ 2
  left : b.left.Valid b.heap b.rows b.inner b.count b.lhs
  right : b.right.Valid b.heap b.inner b.cols b.count b.rhs
  dst : b.dst.Valid b.heap b.rows b.cols b.count .direct
  add : b.acc → b.add.Valid b.heap b.rows b.cols b.count .direct
  modulus : ∀ z < b.count, bits b.dst.packed (8*(48*z+40)) 64 = prime z
  x : b.left.Contains v.x b.prog.init b.rows b.inner b.count b.lhs
  y : b.right.Contains v.y b.prog.init b.inner b.cols b.count b.rhs
  vadd : b.acc → b.add.Contains v.v b.prog.init b.rows b.cols b.count .direct

def factors (l : Loc) : Prop :=
  ∃ z < b.count, b.left.used b.rows b.inner z l ∨ b.right.used b.inner b.cols z l

/-- Intersections of views are stated on their physical bytes. -/
structure Separate : Prop where
  source : ∀ z < b.count, ∀ l, b.dst.used b.rows b.cols z l → ¬b.factors l
  limbs : ∀ z < b.count, ∀ u < b.count, ∀ l, b.dst.used b.rows b.cols z l →
    b.dst.used b.rows b.cols u l → z = u
  addend : b.acc → ∀ z < b.count, ∀ u < b.count, ∀ l, b.dst.used b.rows b.cols z l →
    b.add.used b.rows b.cols u l → z = u ∧ b.dst.buf z = b.add.buf u

def read (l : Loc) := Sum.argsOnly l ∨ b.factors l

def offset (t : b.ThreadId) := poly t * 1024 + word t

def store (t : b.ThreadId) (l : Loc) :=
  term t = 0 ∧ (b.dst.buf (limb t)).field 4 (b.offset t) l

def extra (t : b.ThreadId) (l : Loc) :=
  b.acc = true ∧ term t = 0 ∧ (b.add.buf (limb t)).field 4 (b.offset t) l

def afterReads (t : b.ThreadId) (l : Loc) :=
  Sum.argsOnly l ∨ allSlots t.1.val l ∨ b.extra t l

def reads (c : b.BlockId) (l : Loc) :=
  b.read l ∨ allSlots c.val l ∨ ∃ t : b.ThreadId, t.1 = c ∧ b.extra t l

def outputs (c : b.BlockId) (l : Loc) := ∃ t : b.ThreadId, t.1 = c ∧ b.store t l

def writes (c : b.BlockId) (l : Loc) := allSlots c.val l ∨ b.outputs c l

def xs (v : Values) (z i k : ℕ) (j : Fin b.inner) := v.x z i j k
def ys (v : Values) (z j k : ℕ) (i : Fin b.inner) := v.y z i j k

def partValue (v : Values) (z i j k s : ℕ) :=
  Dot.slice (prime z) (b.xs v z i k) (b.ys v z j k) s

def partialFor (v : Values) (t : b.ThreadId) :=
  b.partValue v (limb t) (row t) (col t) (word t) (term t)

def waiting (v : Values) (t : b.ThreadId) (s : Thread) :=
  Abs s 1287 (barOut (b.partialFor v t) (prime (limb t)) (limb t) (lane t) (term t)
    (word t) (row t) (col t))

end Job

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

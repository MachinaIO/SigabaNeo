import SigabaNeoStd.Lattices.GPU.Runtime.MatrixTerms
import SigabaNeoStd.Lattices.GPU.Runtime.MatrixStart

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Dense
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Dense} {P : Machine (v.call (.dense f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.dense f)).Id} {i k j b x : ℕ}

/-! A dense product in evaluation order, or a negacyclic convolution
over all coefficients. A compact right operand contains signed words,
with either one copy per limb or one copy shared across limbs. -/

def length (f : Dense) (v : Input) := if f.convolution then v.s.degree else 1
def ix (f : Dense) (v : Input) (i j : ℕ) := if f.convolution then j else v.s.j i
def iy (v : Input) (i j : ℕ) :=
  if v.s.j i < j then v.s.degree+v.s.j i-j else v.s.j i-j
def lhs (f : Dense) (v : Input) (i k j : ℕ) :=
  (v.row i*v.terms+k)*v.s.stride + (v.start i+f.ix v i j)
def column (v : Input) (i k : ℕ) := k*v.s.cols+v.col i
def rhs (f : Dense) (v : Input) (i k j : ℕ) :=
  if f.compact && !f.perLimb then column v i k*v.s.degree + iy v i j
  else column v i k*v.s.stride + (v.start i+iy v i j)
def left (f : Dense) (v : Input) (i k j : ℕ) :=
  (v.left (.dense f)).get (f.lhs v i k j)
def raw (f : Dense) (v : Input) (i k j : ℕ) :=
  (v.right (.dense f)).get (f.rhs v i k j)
def right (f : Dense) (v : Input) (i k j : ℕ) :=
  if f.compact then signed (f.raw v i k j) (v.s.q i) else f.raw v i k j
def term (f : Dense) (v : Input) (i k j : ℕ) :=
  f.right v i k j * f.left v i k j % v.s.q i
def inner (f : Dense) (v : Input) (i k init : ℕ) : ℕ → ℕ
  | 0 => init
  | j+1 => accumulate (v.s.q i) (decide (v.s.j i < j)) (inner f v i k init j) (f.term v i k j)
def acc (f : Dense) (v : Input) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => f.inner v i k (acc f v i k) (f.length v)
def partialSum (f : Dense) (v : Input) (i k : ℕ) := f.inner v i k (f.acc v i k)
def value (f : Dense) (v : Input) (i : ℕ) := f.acc v i v.terms

def regs (f : Dense) (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  [(534,i),(536,v.s.count),(542,(v.call (.dense f)).step),(539,f.length v),
   (538,IntOp.bit f.convolution),(527,f.compact.toNat)] ++ v.shared L
def cycle (f : Dense) (v : Input) (L : PtxHeapLayout 2 1) : Cycle :=
  ⟨657,1013,1012,825,f.regs v L⟩

theorem length_pos (h : Valid v (.dense f)) : 0 < f.length v := by
  rw [length];split
  · exact h.shape.degree
  · decide

theorem length_le (h : Valid v (.dense f)) : f.length v ≤ v.s.degree := by
  rw [length];split
  · exact le_rfl
  · exact h.shape.degree

theorem length_lt (h : Valid v (.dense f)) : f.length v < B :=
  (length_le h).trans_lt h.shape.small.2.2.1

theorem ix_lt (h : Valid v (.dense f)) (i : ℕ) (hj : j < f.length v) :
    f.ix v i j < v.s.degree := by
  rw [ix];split
  · exact hj.trans_le (length_le h)
  · exact h.shape.j _

theorem iy_lt (h : Valid v (.dense f)) (i : ℕ) (hj : j < f.length v) :
    iy v i j < v.s.degree := by
  have := hj.trans_le (length_le h)
  have := h.shape.j i
  unfold iy;split <;> omega

theorem lhs_lt (h : Valid v (.dense f)) (hi : i < v.s.count) (hk : k < v.terms)
    (hj : j < f.length v) : f.lhs v i k j < (v.left (.dense f)).count :=
  Coord.pack (Coord.pack (h.row hi) hk) (h.atSlot i (ix_lt h i hj))

theorem rhs_lt (h : Valid v (.dense f)) (i : ℕ) (hk : k < v.terms)
    (hj : j < f.length v) : f.rhs v i k j < (v.right (.dense f)).count := by
  have c : column v i k < v.terms*v.s.cols := Coord.pack hk (h.col i)
  change _ < v.terms*v.s.cols*f.unitSize v.s
  rw [rhs,unitSize]
  split
  · exact Coord.pack c (iy_lt h i hj)
  · exact Coord.pack c (h.atSlot i (iy_lt h i hj))

theorem acc_lt (h : Valid v (.dense f)) (i k : ℕ) : f.acc v i k < v.s.q i := by
  cases k with
  | zero => exact (h.shape.q i).1
  | succ k =>
    rw [acc]
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (length_pos h).ne'
    rw [ha,inner]
    exact below (h.shape.q i).1 _ _ _

theorem partial_lt (h : Valid v (.dense f)) (i k j : ℕ) : f.partialSum v i k j < v.s.q i := by
  cases j with
  | zero => exact acc_lt h i k
  | succ j => exact below (h.shape.q i).1 _ _ _

theorem raw_lt (h : Valid v (.dense f)) (i k j : ℕ) : f.raw v i k j < B := by
  apply ((v.right (.dense f)).fits _).trans_le
  change 2^(8*(if f.compact then 8 else v.s.width)) ≤ B
  split
  · exact le_rfl
  · exact h.shape.limit

theorem right_lt (h : Valid v (.dense f)) (i k j : ℕ) : f.right v i k j < B := by
  rw [right]
  split
  · exact (signed_lt (h.shape.q i).1 _).trans_le (h.shape.q i).2
  · exact raw_lt h i k j

theorem product_eq (h : Valid v (.dense f)) (i k j : ℕ) :
    Wide.product (f.right v i k j) (f.left v i k j) (v.s.q i) = f.term v i k j :=
  Wide.product_eq (right_lt h i k j) (((v.left (.dense f)).fits _).trans_le h.shape.limit)
    (h.shape.q i).1 (h.shape.q i).2

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Dense

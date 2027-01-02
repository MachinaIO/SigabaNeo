import SigabaNeoStd.Lattices.GPU.Runtime.MatrixTerms

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Strided
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3650000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Strided} {P : Machine (v.call (.strided f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.strided f)).Id} {i k j b x : ℕ}

/-! A strided convolution can share a row, an entire matrix or the
right-hand vector. The right-hand words have a fixed eight-byte encoding. -/

def leftBase (f : Strided) (v : Input) (i : ℕ) := v.poly i*f.matrix+v.start i
def rightBase (f : Strided) (v : Input) (i : ℕ) := v.poly i*f.row+v.s.j i*f.coeff
def slot (v : Input) (i k : ℕ) := (v.s.j i + v.s.degree - k%v.s.degree)%v.s.degree
def xVal (f : Strided) (v : Input) (i k : ℕ) :=
  (v.left (.strided f)).get (f.leftBase v i+slot v i k)
def yVal (f : Strided) (v : Input) (i k : ℕ) :=
  (v.right (.strided f)).get (f.rightBase v i+k)
def negative (v : Input) (i k : ℕ) :=
  decide (v.s.j i < k%v.s.degree) ^^ decide (k/v.s.degree%2 = 1)
def term (f : Strided) (v : Input) (i k : ℕ) :=
  f.yVal v i k*f.xVal v i k%v.s.q i
def acc (f : Strided) (v : Input) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => accumulate (v.s.q i) (negative v i k) (acc f v i k) (f.term v i k)
def value (f : Strided) (v : Input) (i : ℕ) := f.acc v i v.terms

def regs (f : Strided) (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  [(270,i),(272,v.s.count),(277,(v.call (.strided f)).step),(274,neg64 v.s.stride)] ++
    v.shared L
def cycle (f : Strided) (v : Input) (L : PtxHeapLayout 2 1) : Cycle :=
  ⟨331,1013,638,526,f.regs v L⟩

theorem acc_lt (h : Valid v (.strided f)) (i k : ℕ) : f.acc v i k < v.s.q i := by
  cases k with
  | zero => exact (h.shape.q i).1
  | succ k => exact below (h.shape.q i).1 _ _ _

theorem left_lt (h : Valid v (.strided f)) (hi : i < v.s.count) (k : ℕ) :
    f.leftBase v i+slot v i k < (v.left (.strided f)).count := by
  have p := Nat.mul_le_mul_right f.matrix (show v.poly i ≤ v.s.polys-1 from
    Nat.le_sub_one_of_lt (h.poly hi))
  have b := h.atSlot i (show slot v i k < v.s.degree from Nat.mod_lt _ h.shape.degree)
  rw [leftBase,Nat.add_assoc]
  change _ < (v.s.polys-1)*f.matrix+v.s.stride
  exact Nat.add_lt_add_of_le_of_lt p b

theorem right_lt (h : Valid v (.strided f)) (hi : i < v.s.count) (hk : k < v.terms) :
    f.rightBase v i+k < (v.right (.strided f)).count := by
  have p := Nat.mul_le_mul_right f.row (Nat.le_sub_one_of_lt (h.poly hi))
  have c := Nat.mul_le_mul_right f.coeff (Nat.le_sub_one_of_lt (h.shape.j i))
  rw [rightBase]
  change _ < (v.s.polys-1)*f.row+(v.s.degree-1)*f.coeff+v.terms
  exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add p c) hk

theorem prod_eq (h : Valid v (.strided f)) (i k : ℕ) :
    Wide.product (f.yVal v i k) (f.xVal v i k) (v.s.q i) = f.term v i k :=
  Wide.product_eq ((v.right (.strided f)).fits _)
    ((Buffer.fits (v.left (.strided f)) _).trans_le h.shape.limit)
    (h.shape.q i).1 (h.shape.q i).2

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Strided

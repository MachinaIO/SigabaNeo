import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixJob

/-! # Arithmetic of the row, column, coefficient and strided views -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

variable {x y r a : ℕ}

theorem within64 (hx : x < 2^32) : x < 2^64 := hx.trans (by decide)

theorem takeRow (hr : r < 2^32) (hx : x < a) (ha : a < 2^32) :
    (x+r*a%2^64)%2^64 = x+r*a := by
  have bound := Coordinates.bound hx hr
  have e : x+r*a < 2^64 := by
    rw [Nat.add_comm,Nat.mul_comm r]
    exact bound.trans_le (Nat.mul_le_mul_right _ ha.le)
  rw [Nat.add_mod_mod,Nat.mod_eq_of_lt e]

theorem row_eq (hx : x < a) (r : ℕ) : (x+r*a)/a = r := by
  rw [Nat.mul_comm r,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hx,Nat.zero_add]

theorem col_eq (hx : x < 2^64) (a : ℕ) :
    DoubleWord.minus x ((x/a*a)%2^64) = x%a := by
  have h := Nat.div_mul_le_self x a
  rw [Nat.mod_eq_of_lt (h.trans_lt hx),DoubleWord.minus_eq _ _ (by omega),
    Nat.mul_comm]
  have := Nat.mod_add_div x a
  unfold DoubleWord.base
  omega

def View.addrCode (v : View) (r c i : ℕ) :=
  ((((v.row*r%2^64+v.addr)%2^64+v.col*c%2^64)%2^64+v.inc*i%2^64)%2^64)

theorem View.address (v : View) (r c i : ℕ) : v.addrCode r c i = v.ptr r c i := by
  simp only [addrCode,ptr,Nat.mod_add_mod,Nat.add_mod_mod]

theorem View.read_at (v : View) (r c i : ℕ) :
    IntOp.disp (v.addrCode r c i) = v.ptr r c i := by
  rw [address,disp_eq (show v.ptr r c i < 2^64 from Nat.mod_lt _ (by decide))]

theorem Setup.target (u : Setup b d heap c) (hi : i < b.extent c) :
    d.o.ptr (b.row c) (b.col c) (b.coeff c i) =
      d.o.ptr (b.row c) (b.col c) (b.start c)+d.o.w*i := by
  have pos : 0 < d.o.w := by have := u.layout.dst.size; omega
  have lim := u.layout.target.lt u.placed pos hi
  conv =>
    lhs
    unfold View.ptr Plan.coeff
    rw [Nat.mul_add,← Nat.add_assoc,← Nat.mod_add_mod, u.layout.step]
  unfold View.ptr at lim
  rw [u.layout.step] at lim
  rw [View.ptr,u.layout.step]
  exact Nat.mod_eq_of_lt lim

theorem Setup.leftIndex (u : Setup b d heap c) (hj : j < b.inner) :
    (j+b.row c*b.inner%2^64)%2^64 = j+b.row c*b.inner :=
  takeRow ((u.valid.row_lt c).trans u.valid.leftDims.1) hj u.valid.leftDims.2

theorem Setup.rightIndex (u : Setup b d heap c) (hj : j < b.inner) :
    (j*b.cols%2^64+b.col c)%2^64 = b.col c+j*b.cols := by
  rw [Nat.add_comm]
  exact takeRow (hj.trans u.valid.leftDims.2) (u.valid.col_lt c) u.valid.rightDims.1

theorem Setup.leftBound (u : Setup b d heap c) (hj : j < b.inner) :
    j+b.row c*b.inner < 2^64 := (u.leftIndex hj).symm.trans_lt (Nat.mod_lt _ (by decide))

theorem Setup.rightBound (u : Setup b d heap c) (hj : j < b.inner) :
    b.col c+j*b.cols < 2^64 := (u.rightIndex hj).symm.trans_lt (Nat.mod_lt _ (by decide))

theorem leftPtr (v : View) (hr : r < 2^32) (hj : j < a) (ha : a < 2^32) (i : ℕ) :
    let x := (j+r*a%2^64)%2^64
    IntOp.disp (v.addrCode r (DoubleWord.minus x ((r*a)%2^64)) i) = v.ptr r j i := by
  rw [takeRow hr hj ha]
  have bound := (takeRow hr hj ha).symm.trans_lt (Nat.mod_lt _ (by decide))
  have eq := col_eq bound a
  rw [row_eq hj, Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj] at eq
  dsimp only
  rw [eq,View.read_at]

theorem rightPtr (v : View) (hr : r < 2^32) (hj : j < a) (ha : a < 2^32) (i : ℕ) :
    IntOp.disp (v.addrCode r (DoubleWord.minus (j+r*a) ((r*a)%2^64)) i) = v.ptr r j i := by
  have h := leftPtr v hr hj ha i
  simp only [takeRow hr hj ha] at h
  exact h

theorem param_pos {a n : ℕ} {o : ℤ} (eq : (a:ℤ)+o = n) (lt : n < 2^64) :
    ofInt 64 ((a:ℤ)+o) = n := by rw [eq,asNat,Nat.mod_eq_of_lt lt]

theorem Setup.param (u : Setup b d heap c) {a : ℕ} (ha : a ≤ 1048576)
    (o : ℕ) (ho : o ≤ 40) :
    ofInt 64 ((↑(a+b.field c:ℕ):ℤ)+↑o) = a+b.field c+o := by
  have := u.valid.z16 c
  exact param_pos (by omega) (by unfold Plan.field; omega)

theorem Setup.recip (u : Setup b d heap c) (o : ℕ) (ho : o ≤ 8) :
    ofInt 64 ((↑(b.muBase c):ℤ)+↑o) = b.muBase c+o := by
  have := u.valid.z16 c
  exact param_pos (by omega) (by unfold Plan.muBase; omega)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

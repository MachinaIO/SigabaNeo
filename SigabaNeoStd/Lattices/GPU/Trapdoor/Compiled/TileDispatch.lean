import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileGroup

/-! # Radix dispatch and fixed register facts for a pass -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


variable {a' : ℕ}

structure Round (b : Plan) (κ : Bool) (r j : ℕ) : Prop where
  h : b.Tiled κ
  pos : 0 < r
  upper : r ≤ b.n.log2
  width : Tile.bits κ r = j

def toHalf (j : ℕ) := AluOp.apply (.cvt 16 32 false) [j]
def shortBit (j : ℕ) := taken (AluOp.apply (.setp .eq 16 true) [toHalf j,1])
def longBit (j : ℕ) := taken (AluOp.apply (.setp .ne 16 true) [toHalf j,2])

namespace Round

theorem lim (x : Round b κ r j) : r < 2^32 :=
  lt_of_le_of_lt (x.upper.trans x.h.high) (by decide)

theorem fit (x : Round b κ r j) : gap b κ r+j ≤ b.n.log2 := by
  rw [← x.width]
  exact shift_ok _ x.pos x.upper

theorem le (x : Round b κ r j) : gap b κ r+j ≤ 12 := x.fit.trans x.h.high
theorem level (x : Round b κ r j) : gap b κ r ≤ 12 := (Nat.le_add_right ..).trans x.le

theorem sum (x : Round b false r j) : r = gap b false r+j := by
  have l := (bits_ok false x.pos).2
  rw [gap,← x.width]
  exact (Nat.sub_add_cancel l).symm

theorem one (x : Round b false r 1) : (r+4294967295)%2^32 = gap b false r := by
  have := x.sum
  have := x.lim
  omega

theorem two (x : Round b false r 2) : (r+4294967294)%2^32 = gap b false r := by
  have := x.sum
  have := x.lim
  omega

theorem mid (x : Round b false r 2) : (r+4294967295)%2^32 = gap b false r+1 := by
  have := x.sum
  have := x.lim
  omega

theorem forwardLess (x : Round b false r j) :
    AluOp.apply (.sub 32) [b.n.log2,r] = b.n.log2-(gap b false r+j) := by
  rw [sub_eq (by have := x.h.high;omega) x.upper,← x.sum]

theorem inverse (x : Round b true r j) : inverseBits r = j :=
  (invBits_eq x.lim).trans x.width

theorem next (x : Round b true r j) (ha : a' ≤ j) :
    (gap b true r+a')%2^32 = gap b true r+a' :=
  Nat.mod_eq_of_lt (by have := x.le;omega)

theorem less (x : Round b κ r j) (ha : a' ≤ j) (eq : i = gap b κ r+a') :
    AluOp.apply (.sub 32) [b.n.log2,i] = b.n.log2-(gap b κ r+a') := by
  rw [eq,sub_eq (by have := x.h.high;omega) (by have := x.fit;omega)]

theorem eligible (x : Round b κ r j) (a : b.Lane) :
    taken (geU 32 a.val b.m) = false := by
  have := x.h.sizeOf
  rw [geU_eq (by omega) (by omega),taken_bit,decide_eq_false (by omega)]

theorem small (x : Round b κ r j) (a : b.Lane) :
    taken (geU 32 a.val (b.n/2)) = false := by
  have := x.h.hi
  have := x.h.exact
  rw [geU_eq (by omega) (by omega),taken_bit,decide_eq_false (by omega)]

end Round

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

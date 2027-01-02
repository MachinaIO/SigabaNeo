import SigabaNeoStd.GPU.PTX.Block.Check
import SigabaNeoStd.GPU.PTX.Grid.Index

/-! Common verification conditions for addresses, comparisons and
the two integer division widths emitted by the CUDA compiler. -/

namespace PtxSym.Block.Scalar.IntOp
open Lachesis

def extend (a : ℕ) := a%2^32%2^64
def wide (a b : ℕ) := ofInt (2*32) (product 32 false a b)
def disp (a : ℕ) := ofInt 64 ((a:ℤ) + 0)
def ptr (a x k : ℕ) := disp ((a+(x <<< k)%2^64)%2^64)
def bit (b : Bool) := if b then (1:ℕ) else 0
def taken (p : ℕ) := (p != 0) == true
def high (a b : ℕ) := ((((a ||| b)%2^64) &&& 18446744069414584320)%2^64)
def narrow (a : ℕ) := a%2^64%2^32

theorem asNat (w a : ℕ) : ofInt w a = a%2^w := by
  rw [ofInt,show (2:ℤ)^w = ↑((2:ℕ)^w) by simp,← Int.natCast_emod,Int.toNat_natCast]

variable {x y p k : ℕ}

theorem extend_eq (h : x < 2^32) : extend x = x := by
  rw [extend,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega)]

theorem wide_eq (hx : x < 2^32) (hy : y < 2^32) : wide x y = x*y := by
  simp only [wide,product,Bool.false_eq_true,ite_false,asNat,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]
  have h := Nat.mul_lt_mul_of_lt_of_lt hx hy
  exact Nat.mod_eq_of_lt (by omega)

theorem disp_eq (h : x < 2^64) : disp x = x := by
  rw [disp,add_zero,asNat,Nat.mod_eq_of_lt h]

theorem ptr_eq (h : p+2^k*x < 2^64) : ptr p x k = p+2^k*x := by
  rw [ptr,Nat.shiftLeft_eq,Nat.mul_comm x,Nat.mod_eq_of_lt (show 2^k*x < 2^64 by omega),Nat.mod_eq_of_lt h,
    disp_eq h]

theorem taken_bit (b : Bool) : taken (bit b) = b := by cases b <;> rfl

theorem ge (hx : x < 2^64) (hy : y < 2^64) :
    taken (bit (Cmp.ge.on 64 false x y)) = decide (y ≤ x) := by
  simp only [taken_bit,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Int.ofNat_le]

theorem signed32 (hx : x < 2^32) (hy : y < 2^32) :
    Cmp.eq.on 32 true x y = true ↔ x = y := by
  simp only [Cmp.on,ite_true,Cmp.test,beq_iff_eq,toInt,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  split_ifs <;> omega

theorem signed64 (hx : x < 2^64) (hy : y < 2^64) :
    Cmp.eq.on 64 true x y = true ↔ x = y := by
  simp only [Cmp.on,ite_true,Cmp.test,beq_iff_eq,toInt,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  split_ifs <;> omega

theorem high_eq (hx : x < 2^64) (hy : y < 2^64) :
    high x y = 0 ↔ x < 2^32 ∧ y < 2^32 := by
  have h := Grid.Index.high_mask (UInt64.ofNat x) (UInt64.ofNat y)
  rw [← UInt64.toNat_inj,UInt64.toNat_and,UInt64.toNat_or,
    UInt64.toNat_ofNat',UInt64.toNat_ofNat',Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  have hxy := Nat.or_lt_two_pow hx hy
  rw [high,Nat.mod_eq_of_lt hxy,Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left hxy)]
  exact h

theorem narrow_test (hx : x < 2^64) (hy : y < 2^64) :
    taken (bit (Cmp.eq.on 64 true (high x y) 0)) = decide (x < 2^32 ∧ y < 2^32) := by
  rw [taken_bit,Bool.eq_iff_iff,signed64 (by unfold high; exact Nat.mod_lt _ (by decide))
    (by decide),decide_eq_true_eq,high_eq hx hy]

theorem narrow_eq (h : x < 2^32) : narrow x = x := by
  rw [narrow,Nat.mod_eq_of_lt (show x < 2^64 by omega),Nat.mod_eq_of_lt h]

theorem exact_rem (w a : ℕ) (hp : 0 < p) (h : p < 2^w) :
    Exact (.rem w false) 2 [a,p] := by
  exact ⟨rfl,by simp [AluOp.unspec,Nat.mod_eq_of_lt h,hp.ne']⟩

theorem exact_div (w a : ℕ) (hp : 0 < p) (h : p < 2^w) :
    Exact (.div w false) 2 [a,p] := by
  exact ⟨rfl,by simp [AluOp.unspec,Nat.mod_eq_of_lt h,hp.ne']⟩

theorem down_rem (hx : x < 2^32) (hp : 0 < p) (h : p < 2^32) :
    extend (narrow x%2^32%(narrow p%2^32)) = x%p := by
  rw [narrow_eq hx,narrow_eq h,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt h,
    extend_eq ((Nat.mod_lt _ hp).trans h)]

end PtxSym.Block.Scalar.IntOp

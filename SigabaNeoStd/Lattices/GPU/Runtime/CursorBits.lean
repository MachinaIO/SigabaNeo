import SigabaNeoStd.Lattices.GPU.Runtime.Cursor
import SigabaNeoStd.Lattices.GPU.Runtime.WordOps

namespace SigabaNeo.Lattices.GPU.Runtime.Sample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

open DoubleWord IntOp Regs BitOps
local notation "B" => (2^64 : ℕ)
variable {x y n k : ℕ}

def cvt (x : ℕ) := AluOp.apply (.cvt 32 64 false) [x]
def sub32 (x y : ℕ) := AluOp.apply (.sub 32) [x,y]
def eq32 (x y : ℕ) := AluOp.apply (.setp .eq 32 true) [x,y]
theorem cvt_eq (b : x < 2^32) : cvt x = x := narrow_eq b

theorem eq32_eq (a : x < 2^32) (b : y < 2^32) : eq32 x y = bit (decide (x=y)) := by
  have e : Cmp.eq.on 32 true x y = decide (x=y) := by
    rw [Bool.eq_iff_iff,IntOp.signed32 a b,decide_eq_true_eq]
  exact congrArg IntOp.bit e

theorem sub32_eq (a : x < 2^32) (b : y ≤ x) : sub32 x y = x-y := by
  rw [sub32,IntOp.wrap_sub _ _ (by omega)];omega

theorem diff_eq (a : x < B) (b : y ≤ x) : minus x y = x-y := by
  rw [minus_eq _ _ (by omega)];unfold base;omega

theorem shrMask (b : n ≤ 64) :
    shr 18446744073709551615 (64-n) = 2^n-1 := by
  rw [shr_eq (by decide) (by omega)]
  have eq : 2^n*2^(64-n) = B := by rw [← pow_add,Nat.add_sub_of_le b]
  have pos : 0 < 2^n := by positivity
  have p : 0 < 2^(64-n) := by positivity
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul,eq,Nat.one_mul];omega
  · rw [Nat.sub_add_cancel pos,eq];decide

def lowMask (x n : ℕ) :=
  mask x (shr 18446744073709551615 (cvt (minus 64 n)))

theorem lowMask_eq (x : ℕ) (b : n ≤ 64) : lowMask x n = x%2^n := by
  rw [lowMask,diff_eq (by decide) b,cvt_eq (by omega),shrMask b,mask_eq _ b]

def leftover (x k : ℕ) := IntOp.choose 0 (shr x k) (eq32 k 64)
theorem leftover_eq (hx : x < B) (b : k ≤ 64) : leftover x k = x/2^k := by
  rw [leftover,shr_eq hx b,eq32_eq (by omega) (by decide),choose_eq]
  split
  · rename_i e;rw [of_decide_eq_true e];exact (Nat.div_eq_of_lt hx).symm
  · rfl

def popCount (x : ℕ) := ((List.range 64).filter x.testBit).length
theorem popBound (x : ℕ) : popCount x ≤ 64 :=
  (List.length_filter_le _ _).trans List.length_range.le
theorem pop_eq (x : ℕ) :
    AluOp.apply (.cvt 64 32 false) [AluOp.apply (.popc 64) [x]] = popCount x :=
  extend_eq (x:=popCount x) (by have := popBound x;omega)

end SigabaNeo.Lattices.GPU.Runtime.Sample

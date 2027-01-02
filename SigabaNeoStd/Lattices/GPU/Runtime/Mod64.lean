import Mathlib.Data.ZMod.Basic
import SigabaNeoStd.Lattices.GPU.Runtime.Transfers

namespace SigabaNeo.Lattices.GPU.Runtime.Mod64
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

/-! Equalities between address expressions after word-size wraparound.
This is also useful when nvcc folds a quotient correction into the pointer. -/
open DoubleWord Reduction Regs
local notation "B" => (2^64 : ℕ)
local notation "Z" => ZMod (2^64)
variable {x y d i : ℕ}

theorem cast_mod (x : ℕ) : ((x%B:ℕ) : Z) = x :=
  (ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod ..)

theorem cast_int (x : ℤ) : (ofInt 64 x : Z) = x := by
  rw [ofInt,← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact ZMod.intCast_mod x B

theorem cast_plus (x y : ℕ) : (plus x y : Z) = (x:Z)+y := by
  rw [plus_eq,base,cast_mod,Nat.cast_add]

theorem cast_low (x y : ℕ) : (low x y : Z) = (x:Z)*y := by
  rw [low_eq,base,cast_mod,Nat.cast_mul]

theorem cast_minus (x y : ℕ) : (minus x y : Z) = (x:Z)-y := by
  change (ofInt 64 ((x:ℤ)-y) : Z) = _
  rw [cast_int,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem cast_neg (x : ℕ) : (neg64 x : Z) = -(x:Z) := by
  change (ofInt 64 (-(x:ℤ)) : Z) = _
  rw [cast_int,Int.cast_neg,Int.cast_natCast]

theorem cast_offset (x y : ℕ) : (offset x y : Z) = (x:Z)+y := by
  rw [offset_eq,cast_mod,Nat.cast_add]

theorem cast_shift (x : ℕ) (hj : y ≤ 64) : (scaled x y : Z) = (x:Z)*2^y := by
  rw [scaled_eq hj,cast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem eq (hx : x < B) (hy : y < B) (h : (x:Z) = y) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  exact h

theorem plus_lt (x y : ℕ) : plus x y < B := Nat.mod_lt _ (by decide)
theorem low_lt (x y : ℕ) : low x y < B := Nat.mod_lt _ (by decide)
theorem minus_lt (x y : ℕ) : minus x y < B := by
  change ofInt 64 ((x:ℤ)-y) < B
  have := Int.emod_lt_of_pos ((x:ℤ)-y) (show (0:ℤ) < 2^64 by decide)
  unfold ofInt;omega

def cut (x d : ℕ) :=
  IntOp.choose 0 d (IntOp.ltU 64 (residual x d (inverse d)) d)

theorem shiftRow (hi : i < B) (hd : 0 < d) (lim : d < B) (row : ℕ) :
    minus (plus i (low d (minus row (DoubleWord.high i (inverse d))))) (cut i d) =
      (row*d+i%d)%B := by
  apply eq (minus_lt ..) (Nat.mod_lt _ (by decide))
  rw [← mod_eq hi hd lim]
  simp only [modWord,cut,Reduction.residual,cast_mod,cast_minus,cast_plus,cast_low,Nat.cast_add,Nat.cast_mul]
  ring

theorem foldRow (hi : i < B) (hd : 0 < d) (lim : d < B) (row : ℕ) :
    plus (plus (IntOp.choose 0 (neg64 d) (IntOp.ltU 64 (residual i d (inverse d)) d)) i)
      (low d (minus row (DoubleWord.high i (inverse d)))) = (row*d+i%d)%B := by
  apply eq (plus_lt ..) (Nat.mod_lt _ (by decide))
  rw [← remAdd_eq hi hd lim]
  simp only [remAdd,Reduction.residual,cast_mod,cast_minus,cast_plus,cast_low,Nat.cast_add,Nat.cast_mul]
  ring

end SigabaNeo.Lattices.GPU.Runtime.Mod64

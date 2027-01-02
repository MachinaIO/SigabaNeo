import SigabaNeoStd.Lattices.GPU.Runtime.Reduction

namespace SigabaNeo.Lattices.GPU.Runtime.Reduction
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

/-! Carry, borrow, and the zero representative under a runtime modulus.
The argument d is a positive natural number. The device receives d % B. -/

open DoubleWord IntOp
local notation "B" => (2^64 : ℕ)

def sumWord (x y q : ℕ) :=
  let c := plus x y
  minus c (IntOp.choose q 0 (either (ltU 64 c x) (geU 64 c q)))

def subWord (x y q : ℕ) :=
  plus (IntOp.choose q 0 (ltU 64 x y)) (minus x y)

def negWord (x q : ℕ) :=
  IntOp.choose 0 (minus q x) (AluOp.apply (.setp .eq 64 true) [x,0])

variable {x y d : ℕ}

theorem eq64 (hx : x < B) (hy : y < B) :
    AluOp.apply (.setp .eq 64 true) [x,y] = bit (decide (x=y)) := by
  have cmp : Cmp.eq.on 64 true x y = decide (x=y) := by
    rw [Bool.eq_iff_iff,IntOp.signed64 hx hy,decide_eq_true_eq]
  exact congrArg bit cmp

theorem neg_eq (hx : x < d) (lim : d ≤ B) :
    negWord x (d%B) = (d-x)%d := by
  have xb := hx.trans_le lim
  rw [negWord,eq64 xb (by decide),choose_eq]
  split
  · rename_i e
    simp only [decide_eq_true_eq] at e
    simp [e]
  · rename_i e
    simp only [decide_eq_true_eq] at e
    rw [Nat.mod_eq_of_lt (show d-x < d by omega),minus_eq _ _ (by unfold base;omega)]
    unfold base
    omega

theorem sub_eq (hx : x < d) (hy : y < d) (lim : d ≤ B) :
    subWord x y (d%B) = (x+d-y)%d := by
  rw [subWord,ltU_eq (hx.trans_le lim) (hy.trans_le lim),choose_eq,plus_eq,
    minus_eq _ _ (by unfold base;omega)]
  unfold base
  by_cases h : x < y
  · rw [ite_eq_left (decide_eq_true h),Nat.mod_eq_of_lt (show x+d-y < d by omega)]
    omega
  · rw [ite_eq_right (by simpa using h), Nat.mod_eq_sub_mod (show d ≤ x+d-y by omega),
      Nat.mod_eq_of_lt (show x+d-y-d < d by omega)]
    omega

theorem sum_eq (hx : x < d) (hy : y < d) (lim : d ≤ B) :
    sumWord x y (d%B) = (x+y)%d := by
  have c : plus x y < B := Nat.mod_lt _ (by decide)
  have q : d%B < B := Nat.mod_lt _ (by decide)
  rw [sumWord,ltU_eq c (hx.trans_le lim),geU_eq c q,either_eq,choose_eq,plus_eq]
  split
  · rename_i h
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rw [minus_eq _ _ (by unfold base;omega)]
    unfold base at *
    by_cases b : x+y < d
    · rw [Nat.mod_eq_of_lt b];omega
    · rw [Nat.mod_eq_sub_mod (show d ≤ x+y by omega),
        Nat.mod_eq_of_lt (show x+y-d < d by omega)]
      omega
  · rename_i h
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rw [minus_eq _ _ (by omega)]
    unfold base at *
    rw [Nat.mod_eq_of_lt (show x+y < d by omega)]
    omega

end SigabaNeo.Lattices.GPU.Runtime.Reduction

import SigabaNeoStd.Lattices.GPU.Runtime.Cycle

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

/-! Linearizing bounded rectangular coordinates and folding a fixed
translation into the quotient and remainder correction. -/

namespace Coord

open DoubleWord Reduction
local notation "B" => (2^64 : ℕ)
variable {x y i j n m a : ℕ}

theorem pack (hi : i < n) (hj : j < m) : i*m+j < n*m := by
  exact (Nat.add_lt_add_left hj _).trans_le
    ((Nat.succ_mul i m).symm.le.trans (Nat.mul_le_mul_right _ hi))

theorem unpack (h : x < n*m) (hm : 0 < m) : x/m < n :=
  (Nat.div_lt_iff_lt_mul hm).mpr h

theorem top (hx : x < B) (n : ℕ) : x/n < B := (Nat.div_le_self _ _).trans_lt hx
theorem lower (hx : x < B) (n : ℕ) : x%n < B := (Nat.mod_le _ _).trans_lt hx

theorem low_add (i m j : ℕ) : plus (low i m) j = (i*m+j)%B := by
  rw [plus_eq,low_eq,Nat.mod_add_mod]

theorem plus_low (j i m : ℕ) : plus j (low i m) = (i*m+j)%B := by
  rw [plus_eq,low_eq,Nat.add_mod_mod,Nat.add_comm]

def translatedQuot (x d a : ℕ) :=
  let t := DoubleWord.high x (inverse d)
  plus (plus t a) (IntOp.choose 1 0 (IntOp.geU 64 (minus x (low t d)) d))

def translatedRem (x d a : ℕ) :=
  let r := residual x d (inverse d)
  plus (plus r a) (IntOp.choose 0 (AluOp.apply (.neg 64) [d]) (IntOp.ltU 64 r d))

theorem translate_div (hx : x < B) (hn : 0 < n) (hn' : n < B) (a : ℕ) :
    translatedQuot x n a = (a+x/n)%B := by
  rw [← div_eq hx hn hn']
  simp only [translatedQuot,divWord,Reduction.residual,plus_eq,base,Nat.mod_add_mod,Nat.add_mod_mod]
  congr 1;ring

theorem translate_mod (hx : x < B) (hn : 0 < n) (hn' : n < B) (a : ℕ) :
    translatedRem x n a = (a+x%n)%B := by
  have q : residual x n (inverse n) < B := by rw [residual_eq hx hn];omega
  rw [← mod_eq hx hn hn',translatedRem,modWord,IntOp.ltU_eq q hn',
    IntOp.choose_eq,IntOp.choose_eq,plus_eq,plus_eq,Nat.mod_add_mod]
  have neg : AluOp.apply (.neg 64) [n] = minus 0 n := by simp [minus,AluOp.apply]
  rw [neg,minus_eq 0 n (by unfold base;omega)]
  split <;> rw [minus_eq _ _ (by unfold base;omega)] <;> unfold base <;> omega

end Coord
end SigabaNeo.Lattices.GPU.Runtime

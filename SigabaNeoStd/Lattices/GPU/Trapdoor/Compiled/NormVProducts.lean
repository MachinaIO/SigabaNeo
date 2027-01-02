import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RowEnergy

/-! # Exact low and high words of squares, cross terms and scaled sums -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

theorem square_hi (x : ℤ) :
    let r := DoubleWord.low (lo x) (hi x)
    DoubleWord.plus (DoubleWord.plus (DoubleWord.high (lo x) (lo x)) r) r = hi (x*x) := by
  have e : DoubleWord.low (hi x) (lo x) = DoubleWord.low (lo x) (hi x) := by
    simp only [DoubleWord.low_eq,Nat.mul_comm (hi x)]
  have hx := mul_hi x x
  rw [e] at hx
  exact hx

def doubled (h l : ℕ) :=
  (((h <<< 1)%2^64) ||| ((l%2^64) >>> 63))%2^64

theorem doubled_hi (x : ℤ) : doubled (hi x) (lo x) = hi (2*x) := by
  rw [doubled,Nat.shiftLeft_eq,Nat.mul_comm,Nat.shiftRight_eq_div_pow]
  have e : 2^1*hi x%2^64 = 2^1*(hi x%2^63) := by omega
  rw [e,← Nat.two_pow_add_eq_or_of_lt (i:=1) (by omega :
    lo x%2^64/2^63 < 2^1) (hi x%2^63)]
  unfold lo hi
  omega

theorem doubled_lo (x : ℤ) : (lo x <<< 1)%2^64 = lo (2*x) := by
  rw [Nat.shiftLeft_eq,lo,lo]
  omega

def upperProduct (a b : ℤ) :=
  DoubleWord.plus (DoubleWord.plus (DoubleWord.high (lo a) (lo b))
    (DoubleWord.low (lo a) (hi b))) (DoubleWord.low (hi a) (lo b))

theorem cross_hi (a b : ℤ) :
    doubled (upperProduct a b) (DoubleWord.low (lo a) (lo b)) = hi (2*(a*b)) := by
  rw [upperProduct,mul_hi,mul_lo,doubled_hi]

theorem cross_lo (a b : ℤ) :
    (DoubleWord.low (lo a) (lo b) <<< 1)%2^64 = lo (2*(a*b)) := by
  rw [mul_lo,doubled_lo]

def factor (s : Shape) := (1 <<< Nat.min (s.scale%2^32) 64)%2^64

theorem factor_eq {s : Shape} (h : s.Valid) :
    factor s = lo ((2:ℤ)^s.scale) ∧
    AluOp.apply (.shr 64 true) [factor s,63] = hi ((2:ℤ)^s.scale) := by
  have hs := h.gap_le.2
  have lt : (2:ℕ)^s.scale < 2^63 := Nat.pow_lt_pow_right (by decide) (by omega)
  have e : factor s = lo ((2:ℤ)^s.scale) := by
    rw [factor,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (show s.scale < 2^32 by omega),
      show Nat.min s.scale 64 = s.scale by change min _ _ = _; omega,Nat.one_mul]
    have p := asNat 64 (2^s.scale)
    rw [Int.natCast_pow,Int.cast_ofNat_Int] at p
    exact p.symm
  refine ⟨e,?_⟩
  rw [e,sign_limb]
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast lt

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

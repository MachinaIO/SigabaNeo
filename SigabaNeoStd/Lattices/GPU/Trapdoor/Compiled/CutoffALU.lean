
import SigabaNeoStd.GPU.PTX.Alu
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffSeed

/-! Value-level `AluOp` facts for the seed block at 1857–1887 of
`Reference/decision_refill.ptx`. No register names occur. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym Lachesis

set_option exponentiation.threshold 512

theorem ext_lt (v : ℕ) : ext v < 2 ^ 64 := by
  unfold ext
  split <;> omega

/-- `shr.s64 d, x, 63` is `ext x`. -/
theorem shr_s64_63 (v : ℕ) (hv : v < 2 ^ 64) :
    (AluOp.shr 64 true).apply [v, 63] = ext v := by
  unfold ext
  change ofInt 64 (Lachesis.toInt 64 v / 2 ^ 63) =
    if v < 2 ^ 63 then 0 else 2 ^ 64 - 1
  unfold ofInt Lachesis.toInt
  split <;> split <;> omega

/-- `cvt.u64.u32 d, w` is the zero-extension of the 32-bit word `w`. -/
theorem cvt_u64_u32 {w : ℕ} (hw : w < 2 ^ 32) :
    (AluOp.cvt 64 32 false).apply [w] = w := by
  change (w % 2 ^ 32) % 2 ^ 64 = w
  rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)]

/-- Wrapping 64-bit subtraction in the form `acc` uses. -/
theorem sub_nat {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (AluOp.sub 64).apply [a, b] = (a + 2 ^ 64 - b) % 2 ^ 64 := by
  have e1 : (UInt64.ofNat a).toNat = a := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha]
  have e2 : (UInt64.ofNat b).toNat = b := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hb]
  have h := alu_sub_u64 (UInt64.ofNat a) (UInt64.ofNat b)
  rw [e1, e2] at h
  rw [h, UInt64.toNat_sub, e1, e2]
  congr 1
  omega

/-- `neg.s64` is the 64-bit two's complement. -/
theorem neg_nat {x : ℕ} (hx : x < 2 ^ 64) :
    (AluOp.neg 64).apply [x] = (2 ^ 64 - x) % 2 ^ 64 := by
  have h : (AluOp.neg 64).apply [x] = (AluOp.sub 64).apply [0, x] := by
    change ofInt 64 (-(x : ℤ)) = ofInt 64 ((0 : ℤ) - (x : ℤ))
    rw [Int.zero_sub]
  rw [h, sub_nat (a := 0) (b := x) (by positivity) hx]
  simp

theorem acc_lt (p : ℕ → ℕ) (k : ℕ) : acc p k < 2 ^ 64 := by
  cases k with
  | zero => rw [acc_zero]; exact Nat.mod_lt _ (by positivity)
  | succ k => rw [acc_succ]; exact Nat.mod_lt _ (by positivity)

theorem acc_zero_alu (p : ℕ → ℕ) :
    acc p 0 = (AluOp.neg 64).apply [sum p 0] := by
  rw [acc_zero, neg_nat (x := sum p 0) (by have := sum_lt p 0; omega)]

theorem acc_zero_ptx (p : ℕ → ℕ) :
    acc p 0 = (AluOp.neg 64).apply
      [(AluOp.cvt 64 32 false).apply [sum p 0]] := by
  rw [acc_zero_alu, cvt_u64_u32 (w := sum p 0)
    (by have := sum_lt p 0; omega)]

theorem acc_succ_alu (p : ℕ → ℕ) (k : ℕ) :
    acc p (k + 1) =
      (AluOp.sub 64).apply [ext (acc p k), sum p (k + 1)] := by
  rw [acc_succ, sub_nat (a := ext (acc p k)) (b := sum p (k + 1))
    (ext_lt _) (by have := sum_lt p (k + 1); omega)]

theorem acc_succ_ptx (p : ℕ → ℕ) (k : ℕ) :
    acc p (k + 1) = (AluOp.sub 64).apply
      [(AluOp.shr 64 true).apply [acc p k, 63],
       (AluOp.cvt 64 32 false).apply [sum p (k + 1)]] := by
  rw [acc_succ_alu, shr_s64_63 (acc p k) (acc_lt p k),
    cvt_u64_u32 (w := sum p (k + 1))
      (by have := sum_lt p (k + 1); omega)]

theorem high_alu (p : ℕ → ℕ) :
    high p = (AluOp.add 64).apply [top p, ext (acc p 7)] := rfl

theorem high_ptx (p : ℕ → ℕ) :
    high p = (AluOp.add 64).apply
      [top p, (AluOp.shr 64 true).apply [acc p 7, 63]] := by
  rw [high_alu, shr_s64_63 (acc p 7) (acc_lt p 7)]

theorem sign_alu (p : ℕ → ℕ) :
    sign p = (AluOp.shr 64 true).apply [high p, 63] := by
  rw [sign, shr_s64_63 (high p) (Nat.mod_lt _ (by positivity))]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff

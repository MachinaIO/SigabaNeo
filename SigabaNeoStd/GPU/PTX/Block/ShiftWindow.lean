import SigabaNeoStd.GPU.PTX.Block.Quotient

/-! # Extracting a bit window from the low and high words of a signed integer -/

namespace PtxSym.Block.Scalar.IntOp
open Lachesis

variable {w k d x : ℕ}

theorem cast_ofInt (w : ℕ) (z : ℤ) : (ofInt w z : ℤ) = z%2^w :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem ofInt_lt (w : ℕ) (z : ℤ) : ofInt w z < 2^w := by
  have := Int.emod_lt_of_pos z (show (0:ℤ) < 2^w by positivity)
  apply Int.ofNat_lt.mp
  rw [cast_ofInt]
  simpa using this

theorem wordSlice (z : ℤ) (h : k+d ≤ w) :
    ofInt w z / 2^k % 2^d = ofInt d (z / 2^k) := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod,Int.natCast_ediv,cast_ofInt,cast_ofInt]
  push_cast
  have split : (2:ℤ)^w*(z/2^w) = ((z/2^w)*2^(w-(k+d)))*2^d*2^k := by
    rw [mul_assoc,mul_assoc,← pow_add,← pow_add,show w-(k+d)+(d+k)=w by omega,mul_comm]
  rw [Int.emod_def z,split,Int.sub_mul_ediv_right _ _ (by positivity),Int.sub_mul_emod_self_right]

theorem lowWord (z : ℤ) (h : d ≤ w) : ofInt w z % 2^d = ofInt d z := by
  simpa using wordSlice (w:=w) (k:=0) (d:=d) z (by omega)

theorem joinShift (lo hi : ℕ) (hl : lo < 2^w) (hk : k ≤ w) :
    (lo >>> k ||| (hi <<< (w-k))%2^w)%2^w = (lo+2^w*hi)/2^k%2^w := by
  have h : lo >>> k < 2^(w-k) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,
      Nat.sub_add_cancel hk]
    exact hl
  rw [Nat.or_mod_two_pow,Nat.mod_mod,← Nat.or_mod_two_pow,Nat.lor_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt h,Nat.add_comm,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    show 2^w*hi = hi*2^(w-k)*2^k by rw [mul_assoc,← pow_add,Nat.sub_add_cancel hk,mul_comm],
    Nat.add_mul_div_right _ _ (by positivity)]

theorem join64 (z : ℤ) :
    ofInt 64 z + 2^64*ofInt 64 (z/2^64) = ofInt 128 z := by
  unfold ofInt
  omega

theorem unshiftSign (z : ℤ) (hk : k+32 ≤ 64) :
    narrow (signedRight (ofInt 64 z) k) = ofInt 32 (z/2^k) := by
  have eq : ofInt 64 (toInt 64 (ofInt 64 z)) = ofInt 64 z := by
    unfold ofInt toInt
    split <;> omega
  rw [signedRight_eq _ (by omega),narrow,Nat.mod_eq_of_lt (ofInt_lt ..),
    lowWord _ (by decide),← wordSlice _ hk,eq,wordSlice _ hk]

end PtxSym.Block.Scalar.IntOp

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillTerm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffPack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Accumulator

/-!
# Extraction across the two magnitude registers
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

namespace Term

set_option exponentiation.threshold 400

variable {x s n i : ℕ} {y : ℤ}

theorem left_eq {k : ℕ} (v : ℕ) (hk : k ≤ 64) :
    left v k = v * 2^k % 2^64 := by
  change v <<< min (k%2^32) 64 % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega : k < 2^32),Nat.min_eq_left hk,Nat.shiftLeft_eq]

theorem cross {a b k : ℕ} (ha : a < 2^64) (hk : k ≤ 64) :
    (a / 2^k ||| b * 2^(64-k) % 2^64) % 2^64 =
      (a + 2^64 * b) / 2^k % 2^64 := by
  have e : 2^k * 2^(64-k) = (2:ℕ)^64 := by rw [← pow_add,Nat.add_sub_of_le hk]
  have l : a / 2^k < 2^(64-k) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.mul_comm,e]
    exact ha
  have d : (a + 2^64 * b) / 2^k = a / 2^k + 2^(64-k) * b := by
    rw [← e,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by positivity)]
  rw [d,Nat.add_comm,Nat.two_pow_add_eq_or_of_lt l,Nat.or_comm,
    Nat.mul_comm b,Nat.or_mod_two_pow,Nat.or_mod_two_pow,Nat.mod_mod]

theorem joined_eq {k v : ℕ} (hv : v < 2^128) (hk : k < 128) :
    narrow (joined (v % 2^64) (v / 2^64 % 2^64) k) = v / 2^k % 2^32 := by
  have hh : v / 2^64 < 2^64 := by omega
  rw [narrow,Cutoff.cvt_apply,joined,Nat.mod_eq_of_lt hh]
  split
  · rw [right,Cutoff.shr_apply hh (by omega),Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le (by omega)]
  · rw [right,Cutoff.shr_apply (Nat.mod_lt _ (by decide)) (by omega),left_eq _ (by omega)]
    change (_ ||| _) % 2^64 % 2^32 = _
    rw [cross (Nat.mod_lt _ (by decide)) (by omega),Nat.mod_add_div]
    omega

theorem lo_nat (v : ℕ) : lo v = v % 2^64 := by
  apply Int.ofNat_inj.mp
  unfold lo
  rw [Int.toNat_of_nonneg (by omega)]
  push_cast
  rfl

theorem hi_nat (v : ℕ) : hi v = v / 2^64 % 2^64 := by
  apply Int.ofNat_inj.mp
  unfold hi
  rw [Int.toNat_of_nonneg (by omega)]
  push_cast
  rfl

theorem slice_eq (hy : |y| < 2^127) (s i : ℕ) :
    (slice (lo |y|) (hi |y|) s (32*i) : ℤ) = Accumulator.part y s i := by
  rw [Accumulator.part,Planes.window]
  generalize he : |y| = v at *
  have nn : 0 ≤ v := he ▸ abs_nonneg _
  obtain ⟨v,rfl⟩ := Int.eq_ofNat_of_zero_le nn
  rw [lo_nat,hi_nat,slice]
  split_ifs with h h₁ h₂ h₃ h₄
  all_goals try omega
  · rw [narrow,Cutoff.cvt_apply]
    change (((v % 2^64 % 2^32) <<< min ((s-32*i)%2^32) 32 % 2^32 : ℕ) : ℤ) = _
    rw [Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^32 ∣ 2^64),
      Nat.mod_eq_of_lt (by omega : s - 32*i < 2^32),
      Nat.min_eq_left (by omega : s-32*i ≤ 32),Nat.shiftLeft_eq]
    push_cast
    rfl
  · rw [joined_eq (by omega) (by omega)]
    push_cast
    rfl

end Term


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

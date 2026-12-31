import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Digits

/-!
# PTX masks and signed 24-bit digits
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

def word64 (x : ℤ) := u ((x % 2^64).toNat)
def flag (d : ℤ) : UInt64 := if 2^23 ≤ d then 1 else 0
def sign (d : ℤ) := if 2^23 ≤ d then d - 2^24 else d

theorem low_word (x : ℤ) : low32 (word64 x) = u (u32 x) := by
  rw [low32, word64,toNat_ofNat_lt (by omega)]
  congr 1
  unfold u32
  omega

theorem shiftMask {m n : ℕ} (hn : n ≤ 32) (hm : m+n ≤ 32) (x : UInt64) :
    low32 (shl32 x (u n) &&& u ((2^m-1) <<< n)) = u (x.toNat % 2^m * 2^n) := by
  have hlim : (2^m-1) <<< n < 2^32 := by
    rw [Nat.shiftLeft_eq]
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (by positivity)
  have lt := Nat.and_lt_two_pow (x.toNat <<< n) hlim
  have a : Nat.min ((u n).toNat % 2^32) 32 = n := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    exact Nat.min_eq_left hn
  rw [low32,UInt64.toNat_and,shl32,a,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  have h := Nat.and_mod_two_pow (a := x.toNat <<< n) (b := (2^m-1) <<< n) (n := 32)
  rw [Nat.mod_eq_of_lt hlim] at h
  rw [← h,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt,← Nat.shiftLeft_and_distrib,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq]

theorem bit (x : UInt64) {n : ℕ} (hn : n ≤ 32) :
    low32 (shrw 32 x (u n) &&& 1) = u (x.toNat % 2^32 / 2^n % 2) := by
  rw [low32,UInt64.toNat_and,shrw,toNat_ofNat_lt (by omega : n < 2^64),Nat.mod_eq_of_lt (by omega : n < 2^32),
    show Nat.min n 32 = n from Nat.min_eq_left hn,Nat.shiftRight_eq_div_pow,toNat_ofNat_lt (by
      have := Nat.div_le_self (x.toNat % 2^32) (2^n); omega)]
  change u ((_ &&& 2^1-1) % 2^32) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

def encode (v neg : UInt64) (p : ℕ) :=
  low32 ((if neg = 0 then 0 else u p) + (if neg = 0 then v else low32 (v ||| 4278190080)))

theorem positive {x : ℤ} (h₀ : 0 ≤ x) (h₁ : x < 2^24) (p : ℕ) :
    (u x.toNat).toNat = residue x p := by
  rw [toNat_ofNat_lt (by omega),residue,ite_eq_right (by omega),u32,Int.emod_eq_of_lt h₀ (by omega)]

theorem encode_sign {x : ℤ} (h₀ : 0 ≤ x) (h₁ : x < 2^24) {p : ℕ} (hp : p < 2^32) :
    (encode (u x.toNat) (flag x) p).toNat = residue (sign x) p := by
  unfold encode sign flag
  by_cases hd : 2^23 ≤ x
  · simp only [hd,ite_true,show (1:UInt64) ≠ 0 by decide,ite_false]
    rw [low32_toNat,UInt64.toNat_add,toNat_ofNat_lt (by omega),low32_toNat,UInt64.toNat_or,
      toNat_ofNat_lt (by omega),Nat.or_comm]
    change (p + (2^24 * 255 ||| x.toNat) % 2^32) % 2^64 % 2^32 = _
    rw [← Nat.two_pow_add_eq_or_of_lt (by omega : x.toNat < 2^24),residue,ite_eq_left (by omega)]
    unfold u32
    omega
  · rw [ite_eq_right hd,ite_eq_right hd,ite_eq_left rfl,ite_eq_left rfl,UInt64.zero_add,low32_ofNat (by omega)]
    exact positive h₀ h₁ p

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

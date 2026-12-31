import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Masks

/-!
# The 24-bit windows used by init_digits_kernel

The compiler specializes the left edge, exact word boundaries, and the
last window that may straddle both limbs of the signed 128-bit input.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

def initial (s : ℕ) (v : ℕ → ℤ) : Data := fun i j =>
  Planes.initial (n := 1) (fun _ => v i) s j 0

def masked (x : UInt64) := low32 (x &&& 16777215)

def upper (x : ℤ) := u (bits (word64 x).toNat 32 32)

def extract (x : ℤ) (n : ℕ) := low32 (shrw 64 (word64 x) (u n))

def left (x : ℤ) (n : ℕ) :=
  low32 (shl32 (low32 (word64 x)) (u n) &&& u ((2^(24-n)-1) <<< n))

def right (x : ℤ) (n : ℕ) : UInt64 :=
  if n = 0 then masked (low32 (word64 x))
  else if n < 8 then masked (shrw 32 (low32 (word64 x)) (u n))
  else if n = 8 then shrw 32 (low32 (word64 x)) 8
  else if n = 32 then masked (upper x)
  else if n = 40 then extract x n
  else masked (extract x n)

def piece (x : ℤ) (s j : ℕ) : UInt64 :=
  if 24*j + 24 ≤ 208-s then 0
  else if 24*j < 208-s then left x (208-s-24*j)
  else right x (24*j-(208-s))

theorem mask (v : UInt64) : (masked v).toNat = v.toNat % 2^24 := by
  rw [masked,low32_toNat,UInt64.toNat_and]
  change (v.toNat &&& 2^24-1) % 2^32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

private theorem word_val (x : ℤ) : (word64 x).toNat = (x % 2^64).toNat := by
  rw [word64,toNat_ofNat_lt (by omega)]

theorem extracted (x : ℤ) {n : ℕ} (hn : n ≤ 64) :
    (extract x n).toNat = (x % 2^64).toNat / 2^n % 2^32 := by
  rw [extract,low32_toNat,shrw,toNat_ofNat_lt (by omega : n < 2^64),
    Nat.mod_eq_of_lt (by omega : n < 2^32),show Nat.min n 64 = n from Nat.min_eq_left hn,
    Nat.shiftRight_eq_div_pow,
    word_val,UInt64.toNat_ofNat']
  have eq : (x % 2^64).toNat % 2^64 = (x % 2^64).toNat := by omega
  simp only [eq]
  omega

theorem left_eq (x : ℤ) {n : ℕ} (hn : n ≤ 24) :
    (left x n).toNat = (x % 2^32 * 2^n % 2^24).toNat := by
  rw [left,shiftMask (by omega) (by omega),low_word,toNat_ofNat_lt
    (by unfold u32; omega : u32 x < 2^64)]
  unfold u32
  interval_cases n <;> rw [toNat_ofNat_lt (by omega)] <;> omega

theorem right_eq (x : ℤ) {n : ℕ} (hn : n ≤ 40) :
    (right x n).toNat = (x / 2^n % 2^24).toNat := by
  unfold right
  split_ifs with z l e m f
  · subst n
    rw [mask,low32_toNat,word_val]
    omega
  · rw [mask,shrw,low32_toNat,toNat_ofNat_lt (by omega : n < 2^64),
      Nat.mod_eq_of_lt (by omega : n < 2^32),show Nat.min n 32 = n from Nat.min_eq_left (by omega),
      Nat.shiftRight_eq_div_pow,word_val,
      toNat_ofNat_lt (by have := Nat.div_le_self ((x % 2^64).toNat % 2^32 % 2^32) (2^n); omega)]
    interval_cases n <;> omega
  · subst n
    rw [shrw,low_word,toNat_ofNat_lt (by unfold u32;omega : u32 x < 2^64),Nat.shiftRight_eq_div_pow]
    change (u (u32 x % 2^32 / 2^8)).toNat = _
    unfold u32
    rw [toNat_ofNat_lt (by omega)]
    omega
  · subst n
    rw [mask,upper,bits,toNat_ofNat_lt (by omega),word_val]
    omega
  · subst n
    rw [extracted _ (by decide)]
    omega
  · rw [mask,extracted _ (by omega)]
    interval_cases n <;> omega

theorem piece_eq {s j : ℕ} (hs : s ≤ 30) (v : ℕ → ℤ) (i p : ℕ) (hj : j < 10) :
    (piece (v i) s j).toNat = residue (initial s v i j) p := by
  simp only [initial, Planes.initial, show j ≠ 10 by omega, false_and, ite_false]
  unfold piece Planes.window
  split_ifs
  · rfl
  · rw [left_eq _ (by omega),residue,ite_eq_right (by omega)]
    unfold u32
    omega
  · rw [right_eq _ (by omega),residue,ite_eq_right (by omega)]
    unfold u32
    omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init

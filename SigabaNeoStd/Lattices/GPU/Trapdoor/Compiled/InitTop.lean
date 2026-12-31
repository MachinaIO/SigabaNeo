import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.InitBits

/-!
# The sign bit and both input limbs of the most significant plane
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

def highWord (x : ℤ) := word64 (x / 2^64)

def joined (x : ℤ) (s : ℕ) :=
  low32 (extract x (32+s) ||| shl32 (low32 (highWord x)) (u (32-s)))

def top (x : ℤ) (s : ℕ) := x / 2^(32+s) % 2^24

def lastPiece (x : ℤ) (s : ℕ) :=
  if s ≤ 8 then right x (32+s) else masked (joined x s)

def signBit (x : ℤ) (s : ℕ) :=
  let a := if s = 0 then upper x else if s ≤ 8 then extract x (32+s) else low32 (highWord x)
  low32 (shrw 32 a (u (if s ≤ 8 then 23 else s-9)) &&& 1)

def negative (x : ℤ) (s : ℕ) : UInt64 :=
  if s = 9 then (if highWord x &&& 1 = 1 then 1 else 0)
  else if (signBit x s).toNat % 2^32 = 1 then 1 else 0

private theorem join_eq (x : ℤ) {s : ℕ} (h : 9 ≤ s) (hs : s ≤ 30) :
    (masked (joined x s)).toNat = (top x s).toNat := by
  have hb : (extract x (32+s)).toNat < 2^(32-s) := by
    rw [extracted _ (by omega)]
    interval_cases s <;> omega
  rw [mask,joined,low32_toNat,UInt64.toNat_or,shl32,
    toNat_ofNat_lt (by omega : 32-s < 2^64),Nat.mod_eq_of_lt (by omega : 32-s < 2^32),
    show Nat.min (32-s) 32 = 32-s from Nat.min_eq_left (by omega),
    Nat.shiftLeft_eq,toNat_ofNat_lt (by omega),low32_toNat,highWord,word64,toNat_ofNat_lt (by omega)]
  rw [Nat.or_comm]
  have stretch (a : ℕ) :
      a * 2^(32-s) % 2^32 = 2^(32-s) * (a % 2^s) := by
    rw [Nat.mul_comm,← Nat.mul_mod_mul_left,← pow_add,Nat.sub_add_cancel (by omega)]
  rw [stretch,← Nat.two_pow_add_eq_or_of_lt hb,extracted _ (by omega)]
  unfold top
  interval_cases s <;> omega

theorem lastPiece_eq (x : ℤ) {s : ℕ} (hs : s ≤ 30) :
    lastPiece x s = u (top x s).toNat := by
  apply UInt64.toNat_inj.mp
  rw [toNat_ofNat_lt (by unfold top;omega),lastPiece]
  split
  · exact right_eq _ (by omega)
  · exact join_eq x (by omega) hs

private theorem sign_eq (x : ℤ) {s : ℕ} (hs : s ≤ 30) :
    (signBit x s).toNat = (top x s).toNat / 2^23 := by
  unfold signBit top
  dsimp only
  rw [bit _ (by split <;> omega),toNat_ofNat_lt (by omega)]
  split_ifs with h k
  · subst s
    rw [upper,bits,toNat_ofNat_lt (by omega),word64,toNat_ofNat_lt (by omega)]
    omega
  · omega
  · rw [extracted _ (by omega)]
    interval_cases s <;> omega
  · rw [low32_toNat, highWord,word64,toNat_ofNat_lt (by omega)]
    interval_cases s <;> omega

theorem negative_eq (x : ℤ) {s : ℕ} (hs : s ≤ 30) :
    negative x s = flag (top x s) := by
  rw [negative,sign_eq x hs,flag]
  by_cases h : s = 9
  · subst s
    have m : (highWord x &&& 1) = 1 ↔ 2^23 ≤ top x 9 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_and,UInt64.toNat_one,highWord,word64,
        toNat_ofNat_lt (by omega),show (1:ℕ) = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      unfold top
      omega
    simp only [ite_true,m]
  · rw [ite_eq_right h]
    unfold top
    split_ifs <;> first | rfl | omega

theorem highest {s p : ℕ} (hs : s ≤ 30) (v : ℕ → ℤ) (i : ℕ) (hp : p < 2^32) :
    (encode (lastPiece (v i) s) (negative (v i) s) p).toNat = residue (initial s v i 10) p := by
  rw [lastPiece_eq _ hs,negative_eq _ hs,encode_sign (by unfold top;omega) (by unfold top;omega) hp]
  simp only [initial,Planes.initial,true_and,Planes.window,ite_eq_right (show ¬24*10+24 ≤ 208-s by omega),
    ite_eq_right (show ¬24*10 < 208-s by omega),show 24*10-(208-s) = 32+s by omega]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init

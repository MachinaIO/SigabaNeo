import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Masks

/-!
# Digit windows in the compiled base-two initializer
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

namespace Init

def initial (v : ℕ → ℤ) : Data := fun i j => Planes.initial (n := 1) (fun _ => v i) 0 j 0

theorem zeroes (v : ℕ → ℤ) (i : ℕ) {j : ℕ} (h : j < 8) (p : ℕ) :
    residue (initial v i j) p = 0 := by
  simp only [initial,Planes.initial,Planes.window,show 24*j + 24 ≤ 208 - 0 by omega,
    ite_true,show j ≠ 10 by omega,false_and,ite_false]
  rfl

def eighth (x : UInt64) := low32 (shl32 (low32 x) 16 &&& 16711680)
def ninth (x : UInt64) := shrw 32 (low32 x) 8

theorem lower (v : ℕ → ℤ) (i p : ℕ) :
    (eighth (word64 (v i))).toNat = residue (initial v i 8) p := by
  change (low32 (shl32 (low32 _) (u 16) &&& u ((2^8-1) <<< 16))).toNat = _
  rw [shiftMask (by decide) (by decide),low_word,toNat_ofNat_lt (by unfold u32;omega : u32 (v i) < 2^64),
    toNat_ofNat_lt (by omega)]
  change _ = residue (v i % 2^32 * 2^16 % 2^24) _
  rw [residue,ite_eq_right (by omega)]
  unfold u32
  omega

theorem middle (v : ℕ → ℤ) (i p : ℕ) :
    (ninth (word64 (v i))).toNat = residue (initial v i 9) p := by
  rw [ninth,shrw,low_word,toNat_ofNat_lt (by unfold u32;omega : u32 (v i) < 2^64),Nat.shiftRight_eq_div_pow]
  change (u (u32 (v i) % 2^32 / 2^8)).toNat = residue (v i / 2^8 % 2^24) p
  rw [toNat_ofNat_lt (by omega),residue,ite_eq_right (by omega)]
  unfold u32
  omega

def top (x : ℤ) := x / 2^32 % 2^24
def upper (x : ℤ) := u (bits (word64 x).toNat 32 32)

theorem mask (x : ℤ) : low32 (upper x &&& 16777215) = u (top x).toNat := by
  rw [low32,UInt64.toNat_and,upper,bits,toNat_ofNat_lt (by omega),word64,toNat_ofNat_lt (by omega)]
  change u ((_ &&& 2^24-1) % 2^32) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  congr 1
  unfold top
  omega

theorem test (x : ℤ) : low32 (shrw 32 (upper x) 23 &&& 1) = flag (top x) := by
  rw [show (23:UInt64) = u 23 from rfl,bit (upper x) (by decide : 23 ≤ 32),upper,bits,toNat_ofNat_lt (by omega),
    word64,toNat_ofNat_lt (by omega)]
  unfold flag top
  apply UInt64.toNat_inj.mp
  rw [toNat_ofNat_lt (by omega)]
  split <;> simp only [UInt64.toNat_one,UInt64.toNat_zero] <;> omega

theorem highest (v : ℕ → ℤ) (i : ℕ) {p : ℕ} (hp : p < 2^32) :
    (encode (u (top (v i)).toNat) (flag (top (v i))) p).toNat = residue (initial v i 10) p := by
  rw [encode_sign (by unfold top;omega) (by unfold top;omega) hp]
  simp only [initial,Planes.initial, true_and]
  rfl

end Init

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

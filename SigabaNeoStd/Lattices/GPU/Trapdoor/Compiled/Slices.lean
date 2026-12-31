import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Masks

/-!
# The adjacent 12-bit slices and the sign of the last plane
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

namespace Advance

def shifted (x : UInt64) := low32 (shl32 x 12 &&& 16773120)
def previous (x : UInt64) := shrw 32 (low32 (x &&& 16773120)) 12
def merge (x y : UInt64) := low32 (shifted y ||| previous x)
def topBit (x : UInt64) := low32 (shrw 32 x 11 &&& 1)

theorem previous_eq (x : UInt64) : previous x = u (x.toNat / 2^12 % 2^12) := by
  have h : x.toNat &&& 16773120 < 2^32 := Nat.and_lt_two_pow _ (by decide)
  rw [previous,shrw,low32_toNat,UInt64.toNat_and]
  change u (((x.toNat &&& 16773120) % 2^32 % 2^32) >>> 12) = _
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.shiftRight_and_distrib]
  change u ((x.toNat >>> 12) &&& 2^12-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

theorem merged (x y : UInt64) :
    merge x y = u (x.toNat / 2^12 % 2^12 + y.toNat % 2^12 * 2^12) := by
  have h : shifted y = u (y.toNat % 2^12 * 2^12) :=
    shiftMask (by decide : 12 ≤ 32) (by decide : 12+12 ≤ 32) y
  rw [merge,h,previous_eq,low32,UInt64.toNat_or,toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by omega),Nat.mul_comm (y.toNat % 2^12),
    ← Nat.two_pow_add_eq_or_of_lt (by omega : x.toNat / 2^12 % 2^12 < 2^12)]
  congr 1
  omega

variable (r : ℕ → ℤ) (j : ℕ)

theorem range : 0 ≤ Planes.word r j ∧ Planes.word r j < 2^24 := by
  unfold Planes.word Planes.digit
  omega

def part (r : ℕ → ℤ) (j : ℕ) := low32 (word64 (Planes.acc r j))

theorem part_val : (part r j).toNat = (Planes.acc r j % 2^32).toNat := by
  rw [part,low_word,u32,toNat_ofNat_lt (by omega)]

theorem merge_eq : merge (part r (j+1)) (part r (j+2)) = u (Planes.word r j).toNat := by
  rw [merged,part_val,part_val]
  congr 1
  unfold Planes.word Planes.digit
  omega

theorem top_eq : topBit (part r (j+2)) = flag (Planes.word r j) := by
  have h : topBit (part r (j+2)) = u ((part r (j+2)).toNat % 2^32 / 2^11 % 2) :=
    bit _ (by decide : 11 ≤ 32)
  rw [h,part_val]
  apply UInt64.toNat_inj.mp
  rw [toNat_ofNat_lt (by omega)]
  unfold flag Planes.word Planes.digit
  split <;> simp only [UInt64.toNat_one,UInt64.toNat_zero] <;> omega

def neg (r : ℕ → ℤ) (j : ℕ) := if j = 10 then flag (Planes.word r j) else 0

theorem encode_eq {p : ℕ} (hp : p < 2^32) :
    (encode (u (Planes.word r j).toNat) (neg r j) p).toNat = residue (Planes.stored r j) p := by
  obtain ⟨lo,hi⟩ := range r j
  by_cases h : j = 10
  · rw [neg,ite_eq_left h,encode_sign lo hi hp,Planes.stored]
    simp only [h,true_and,sign]
  · simp only [h,neg,Planes.stored,ite_false,false_and,encode,ite_true,UInt64.zero_add]
    rw [low32_ofNat (by omega)]
    exact positive lo hi p

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStage

/-!
# Address and lane arithmetic of the gadget launch
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {k l c a i tid row out coins : ℕ}

theorem andWord {x b : ℕ} (hx : x < 2^32) (hb : b ≤ 32) :
    low32 (u x &&& u (2^b-1)) = u (x % 2^b) := by
  have pow : 2^b ≤ 2^32 := Nat.pow_le_pow_right (by decide) hb
  have pos : 0 < 2^b := Nat.pow_pos (by decide)
  rw [low32,UInt64.toNat_and,toNat_ofNat_lt (show x < 2^64 by omega),
    toNat_ofNat_lt (show 2^b-1 < 2^64 by omega),Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ pos) pow)]

theorem diffWord {x y : ℕ} (hx : x < 2^32) (hy : y ≤ x) : low32 (u x - u y) = u (x-y) := by
  rw [low32,UInt64.toNat_sub,toNat_ofNat_lt (show x < 2^64 by omega),
    toNat_ofNat_lt (show y < 2^64 by omega)]
  congr 1
  omega

theorem maskWord {d : ℕ} (hd : d ≤ 24) : shl32 (UInt64.ofNat 255) (u d) = u (255*2^d) := by
  have pow : 2^d ≤ 2^24 := Nat.pow_le_pow_right (by decide) hd
  rw [shl32,toNat_ofNat_lt (show d < 2^64 by omega),Nat.mod_eq_of_lt (show d < 2^32 by omega),
    show d.min 32 = d from Nat.min_eq_left (show d ≤ 32 by omega)]
  change u (255 <<< d % 2^32) = _
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

theorem scaleWord (i : ℕ) : shl64 (u i) (UInt64.ofNat 3) = u (8*i) := by
  rw [shl64]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat',UInt64.toNat_ofNat']
  change (i % 2^64) <<< 3 % 2^64 % 2^64 = 8*i % 2^64
  rw [Nat.shiftLeft_eq]
  omega

theorem sumWord (h : k+l < 2^32) : low32 (u k + u l) = u (k+l) := by
  rw [← UInt64.ofNat_add,low32_ofNat h]

theorem nextWord (h : a+1 < 2^32) : low32 (u a + UInt64.ofNat 1) = u (a+1) := by
  rw [← UInt64.ofNat_add,low32_ofNat h]

/-- Move to the next row of 1024 coefficients. -/
theorem shiftWord (h : a < 2^22) : shl32 (u a) (UInt64.ofNat 10) = u (a*1024) := by
  rw [shl32,toNat_ofNat_lt (show a < 2^64 by omega)]
  change u (a <<< 10 % 2^32) = _
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read

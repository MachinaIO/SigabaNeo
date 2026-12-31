import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Recovery

/-!
# Centered 32-bit coefficients shared by the norm, dot and finish kernels
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 310000

open Recovery

def center32 (x : UInt64) :=
  let b : UInt64 := if 1006632960 < x.toNat % 2^32 then 1 else 0
  low32 (x - if b = 0 then 0 else 2013265921)

def center (x : UInt64) := sx32 (center32 x)

theorem center32_eq (x : ZMod 2013265921) :
    center32 (u x.val) = u (u32 (centered x.val)) := by
  have hx := x.val_lt
  rw [center32,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : x.val < 2^32)]
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,UInt64.toNat_sub,toNat_ofNat_lt (by omega : x.val < 2^64),
    toNat_ofNat_lt (by unfold u32;omega)]
  by_cases h : 1006632960 < x.val
  · rw [ite_eq_left h, ite_eq_right (by decide : ¬(1:UInt64) = 0)]
    change (2^64-2013265921+x.val)%2^64%2^32 = _
    unfold u32 centered i32 q
    split_ifs <;> omega
  · rw [ite_eq_right h, ite_eq_left rfl,UInt64.toNat_zero]
    unfold u32 centered i32 q
    split_ifs <;> omega

theorem signed32 {x : ℤ} (hx : |x| < 2^31) :
    Lachesis.toInt 32 (u32 x) = x := by
  rw [abs_lt] at hx
  unfold Lachesis.toInt u32
  split <;> omega

theorem center_eq (x : ZMod 2013265921) :
    (center (u x.val)).toNat = (centered x.val % 2^64).toNat := by
  have hx := lt_of_le_of_lt (centered_range x.val_lt) (by decide : ((q/2 : ℕ) : ℤ) < 2^31)
  rw [center,center32_eq,sx32,
    toNat_ofNat_lt (by unfold u32;omega : u32 (centered x.val) < 2^64),signed32 hx,
    toNat_ofNat_lt (by unfold ofInt;omega)]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

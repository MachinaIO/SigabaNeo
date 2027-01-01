import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Lifting

/-!
# The word reduction shared by the lift and norm kernels

The one-component path loads the low four bytes of each signed 64-bit
proposal coefficient and uses an arithmetic right shift to form both masks.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery Lifting

def reduceWord (x : UInt64) (p : ℕ) : UInt64 :=
  low32 (low32 (asr32 x 31 &&& u p) + x)

theorem mask (x : ℤ) :
    asr32 (u (u32 x)) 31 = if word x < 0 then u (2^32-1) else 0 := by
  have hx : u32 x < 2^32 := by unfold u32; omega
  rw [asr32,toNat_ofNat_lt (by omega)]
  change u (ofInt 32 (word x / 2^31)) = _
  have hl : -(2:ℤ)^31 ≤ word x := by unfold word i32; split <;> omega
  have hh : word x < 2^31 := by unfold word i32; split <;> omega
  split
  · rw [show word x / 2^31 = -1 by omega]; rfl
  · rw [show word x / 2^31 = 0 by omega]; rfl

theorem reduced (x : ℤ) {p : ℕ} (hp : p < 2^32) :
    (reduceWord (u (u32 x)) p).toNat = residue (word x) p := by
  have hx : u32 x < 2^32 := by unfold u32; omega
  have hword : u32 (word x) = u32 x := by unfold word i32 u32; split <;> omega
  have cut : u (2^32-1) &&& u p = u p := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and,toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega),Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hp]
  rw [reduceWord,mask,residue,hword]
  split
  · rw [cut,low32_ofNat hp,low32_toNat,← UInt64.ofNat_add,toNat_ofNat_lt (by omega)]
    omega
  · simp only [UInt64.zero_and,show low32 0 = 0 by rfl,UInt64.zero_add,
      low32_ofNat hx,toNat_ofNat_lt (by omega : u32 x < 2^64)]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift

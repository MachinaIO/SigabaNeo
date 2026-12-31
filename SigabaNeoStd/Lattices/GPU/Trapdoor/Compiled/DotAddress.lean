import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Digits

/-!
# The bit-field insertion in the dot-product input address
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Dot

def locate (i j : ℕ) :=
  let row := low32 (shrw 32 (u i) 10 * 11 + u j)
  insert32 row (low32 (u i &&& 1023)) 10 22

theorem locate_eq {i j : ℕ} (hi : i < 61440) (hj : j < 11) :
    locate i j = u (Digits.address i j) := by
  have shr : shrw 32 (u i) 10 = u (i/1024) := by
    rw [shrw,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    rfl
  have rem : low32 (u i &&& 1023) = u (i%1024) := by
    rw [low32,UInt64.toNat_and,toNat_ofNat_lt (by omega)]
    change u ((i &&& 2^10-1) % 2^32) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  unfold locate
  rw [shr,rem,show (11:UInt64) = u 11 by rfl,← UInt64.ofNat_mul,
    ← UInt64.ofNat_add,low32_ofNat (by omega)]
  unfold insert32 insertField
  dsimp only
  rw [ite_eq_left (by decide : 32 ≤ 10+22)]
  rw [joinBits,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  exact congrArg u (by unfold Digits.address; omega)

end Dot

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

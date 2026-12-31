import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory

/-!
# Addresses of the low and high rows shared by lift and norm_v
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift.Grid.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Workspace word of part `c` of coordinate `i`: `(i/N)*(2*N) + c*N + i%N`. -/
def slot (i c : ℕ) := i/1024*2048+1024*c+i%1024

variable {i : ℕ}

theorem place (hi : i < 2^31) :
    insert32 (shrw 32 (u i) 10) (low32 (u i &&& 1023)) 11 21 = u (slot i 0) := by
  have shr : shrw 32 (u i) 10 = u (i/1024) := by
    rw [shrw,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    rfl
  have rem : low32 (u i &&& 1023) = u (i%1024) := by
    rw [low32,UInt64.toNat_and,toNat_ofNat_lt (by omega)]
    change u ((i &&& 2^10-1) % 2^32) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  rw [shr,rem]
  unfold insert32 insertField
  dsimp only
  rw [ite_eq_left (by decide : 32 ≤ 11+21)]
  rw [joinBits,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  exact congrArg u (by unfold slot; omega)

theorem upper (hi : i < 2^31) : low32 (u (slot i 0) ||| 1024) = u (slot i 1) := by
  have hs : slot i 0 < 2^32 := by unfold slot; omega
  have e : slot i 0 ||| 1024 = slot i 1 := by
    have a := Nat.two_pow_add_eq_or_of_lt (i := 11) (b := i%1024) (by omega) (i/1024)
    have b := Nat.two_pow_add_eq_or_of_lt (i := 10) (b := i%1024) (by omega) 1
    have c := Nat.two_pow_add_eq_or_of_lt (i := 11) (b := 2^10*1+i%1024) (by omega) (i/1024)
    rw [show slot i 0 = 2^11*(i/1024)+i%1024 by unfold slot; omega,
      show slot i 1 = 2^11*(i/1024)+(2^10*1+i%1024) by unfold slot; omega,a,c,b,
      Nat.or_assoc,Nat.or_comm (i%1024)]
  rw [low32,UInt64.toNat_or,toNat_ofNat_lt (by omega)]
  change u ((slot i 0 ||| 1024) % 2^32) = _
  rw [e,Nat.mod_eq_of_lt (by unfold slot; omega)]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift.Grid.Split

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceInput

/-!
# Address and predicate arithmetic at the loop boundaries
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

namespace Advance

variable {i j : ℕ}

theorem plus {k : ℕ} (hi : i < 61440) (hj : j+k ≤ 11) :
    low32 (u (address i j) + u (1024*k)) = u (address i (j+k)) := by
  rw [← UInt64.ofNat_add,show address i j + 1024*k = address i (j+k) by unfold address;omega,
    low32_ofNat (by unfold address;omega)]

def past (j : ℕ) : UInt64 := if 10 < j then 1 else 0
def again (j : ℕ) : UInt64 := if j = 10 then 0 else 1
def last (j : ℕ) : UInt64 := if j = 10 then 1 else 0

theorem bounds (hj : j < 11) :
    (if 10 < (u (j+2)).toNat%2^32 then (1:UInt64) else 0) = past (j+2) := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)];rfl

theorem next (hj : j < 11) : low32 (u (j+2) + 1) = u (j+1+2) := by
  rw [show (1:UInt64) = u 1 from rfl,← UInt64.ofNat_add,low32_ofNat (by omega)]

theorem eq_last (hj : j < 11) :
    (if (u (j+2)).toNat%2^32 = 12 then (1:UInt64) else 0) = last j := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  unfold last
  split_ifs <;> first | rfl | omega

theorem repeat_test (hj : j < 11) :
    (if (low32 (u (j+2) + 1)).toNat%2^32 = 13 then (0:UInt64) else 1) = again j := by
  rw [next hj,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  unfold again
  split_ifs <;> first | rfl | omega

theorem negate (r : ℕ → ℤ) (j : ℕ) :
    (last j &&& flag (Planes.word r j)) &&& 1 = neg r j := by
  unfold last neg flag
  split_ifs <;> rfl

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

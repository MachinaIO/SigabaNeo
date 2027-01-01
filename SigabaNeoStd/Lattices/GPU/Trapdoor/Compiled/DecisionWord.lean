import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-!
# Register and memory representations of a 32-bit word
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem shr_nat (y n : UInt64) (k : ℕ) (hk : n.toNat = k) (le : k ≤ 64) :
    (shrw 64 y n).toNat = y.toNat / 2^k := by
  rw [shrw_toNat,hk,Nat.mod_eq_of_lt y.toNat_lt,Nat.mod_eq_of_lt (by omega),
    show k.min 64 = k from Nat.min_eq_left le,Nat.shiftRight_eq_div_pow]

theorem and_nat (y : UInt64) : (y &&& 4294967295).toNat = y.toNat % 2^32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod y.toNat 32

theorem word_nat (x k : ℕ) : (u (Fixed.word x k)).toNat = Fixed.word x k :=
  toNat_ofNat_lt (lt_trans (Fixed.word_lt x k) (by decide))

theorem word_low (x k : ℕ) : (low32 (u (Fixed.word x k))).toNat = Fixed.word x k := by
  rw [low32_toNat,word_nat,Nat.mod_eq_of_lt (Fixed.word_lt x k)]

theorem word_small (x k : ℕ) : (u (Fixed.word x k)).toNat % 2^32 = Fixed.word x k := by
  rw [word_nat,Nat.mod_eq_of_lt (Fixed.word_lt x k)]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

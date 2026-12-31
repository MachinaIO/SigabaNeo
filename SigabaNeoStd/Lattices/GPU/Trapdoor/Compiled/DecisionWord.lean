import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPackWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-!
# Register and memory representations of a 32-bit word
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem word_nat (x k : ℕ) : (u (Fixed.word x k)).toNat = Fixed.word x k :=
  toNat_ofNat_lt (lt_trans (Fixed.word_lt x k) (by decide))

theorem word_low (x k : ℕ) : (low32 (u (Fixed.word x k))).toNat = Fixed.word x k := by
  rw [low32_toNat,word_nat,Nat.mod_eq_of_lt (Fixed.word_lt x k)]

theorem word_small (x k : ℕ) : (u (Fixed.word x k)).toNat % 2^32 = Fixed.word x k := by
  rw [word_nat,Nat.mod_eq_of_lt (Fixed.word_lt x k)]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

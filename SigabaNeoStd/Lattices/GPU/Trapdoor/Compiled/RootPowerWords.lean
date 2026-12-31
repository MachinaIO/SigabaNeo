import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Power
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRoots
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Butterflies

/-!
# Registers and words of the two power loops in the roots kernel

Both loops of `roots_kernel` keep the table pointer, the entry index and the
three selector words of the header. The auxiliary loop reduces its products
with the constant division sequence of the auxiliary prime.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

/-- The header registers that both loops leave untouched. -/
def kept (ptr : UInt64) (i : ℕ) (a b c : UInt64) : SymRegs :=
  [(6,ptr),(10,u i),(11,a),(16,b),(17,c)]

theorem mulRemAux {x y : ℕ} (hx : x < 2^32) (hy : y < 2^32) :
    modAux (u x * u y) = u (x*y % 2^64 % 1811939329) := by
  apply UInt64.toNat_inj.mp
  rw [modAux_eq, UInt64.toNat_mul,toNat_ofNat_lt (by omega : x < 2^64),
    toNat_ofNat_lt (by omega : y < 2^64),
    toNat_ofNat_lt (by omega : x*y % 2^64 % 1811939329 < 2^64)]

/-- The loop result is the truncated value of `power`. -/
theorem result {p b k : ℕ} (hp1 : 1 < p) (hp : p < 2^32) (hb : b < 2^32) (hk : k < 2^32) :
    powerLoop p 32 1 b k = power p b k := by
  have h := (powerLoop_spec (by omega) hp 32 1 b k (by norm_num) hb hk).2 hp1
  rw [power, Nat.mod_eq_of_lt (h.trans hp)]

theorem zero (p b : ℕ) : power p b 0 = 1 := by
  simp [power, powerLoop]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots

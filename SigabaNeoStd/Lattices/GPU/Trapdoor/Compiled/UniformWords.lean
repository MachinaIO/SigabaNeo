import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Remainder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Recovery
import SigabaNeoStd.Lattices.GPU.Trapdoor.Layout

/-!
# The public and secret rejection windows

The first accepted 64-bit word is reduced by the exact reciprocal-multiply
sequences in the two branches of uniform_kernel. Each failed window writes
zero before the optional shift by two and contributes one to the status.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12.Stream

def mod5 (x : UInt64) := x - shrw 64 (hi64 x 14757395258967641293) 2 * 5

theorem mod5_eq (x : UInt64) : (mod5 x).toNat = x.toNat % 5 := by
  have hx := x.toNat_lt
  have he : (hi64 x 14757395258967641293).toNat = x.toNat * 14757395258967641293 / 2^64 := by
    rw [hi64,UInt64.toNat_ofNat']
    change x.toNat * 14757395258967641293 / 2^64 % 2^64 = _
    omega
  rw [mod5,UInt64.toNat_sub, UInt64.toNat_mul, shrw_toNat, Nat.shiftRight_eq_div_pow,he]
  change (2^64 - (x.toNat * 14757395258967641293 / 2^64 % 2^64 / 4 * 5) % 2^64 +
    x.toNat) % 2^64 = _
  have hh : x.toNat * 14757395258967641293 / 2^64 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt hh,Nat.div_div_eq_div_mul]
  have hd : x.toNat * 14757395258967641293 / (2^64 * 4) = x.toNat / 5 := by omega
  rw [hd]
  omega

abbrev Coin := Fin (2^64)

def coin (v : Coin) := u v.val

theorem coin_val (v : Coin) : (coin v).toNat = v.val := toNat_ofNat_lt v.isLt

theorem publicTest (v : Coin) :
    (if (coin v).toNat < (18446744072537383453 : UInt64).toNat then (1 : UInt64) else 0) =
      if v.val < (2^64-1)/2013265921*2013265921 then 1 else 0 := by
  rw [coin_val]
  rfl

theorem secretTest (v : Coin) :
    coin v = 18446744073709551615 ↔ ¬v.val < (2^64-1)/5*5 := by
  have hv := v.isLt
  rw [← UInt64.toNat_inj,coin_val]
  change v.val = 18446744073709551615 ↔ _
  omega

theorem mainRemainder (v : Coin) :
    low32 (modQ (coin v)) = u (Fin.ofNat 2013265921 v.val).val := by
  rw [low32,modQ_eq,coin_val,Nat.mod_eq_of_lt (by omega : v.val%2013265921 < 2^32)]
  rfl

theorem shortRemainder (v : Coin) : low32 (mod5 (coin v)) = u (Fin.ofNat 5 v.val).val := by
  rw [low32,mod5_eq,coin_val,Nat.mod_eq_of_lt (by omega : v.val%5 < 2^32)]
  rfl

def short (p : ℕ) (v : Fin 5) := Recovery.residue ((v.val : ℤ) - 2) p

theorem shift (p : ℕ) (hp : p = 2013265921 ∨ p = 1811939329) (v : Fin 5) :
    let k := u v.val
    let neg : UInt64 := if Lachesis.toInt 32 k.toNat < Lachesis.toInt 32 2 then 1 else 0
    low32 ((if neg = 0 then 0 else u p) + low32 (k + 4294967294)) = u (short p v) := by
  rcases hp with rfl|rfl <;> fin_cases v <;> rfl

def missing {q : ℕ} (s : Option (Fin q)) : ℕ := if s.isSome then 0 else 1
def result {q : ℕ} [NeZero q] (s : Option (Fin q)) := s.getD 0

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Masks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Remainder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# CRT reconstruction and the arithmetic carry shift
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

namespace Advance

def diff (x y : UInt64) := low32 (low32 (x + 1811939329) - y)
def combine (x y : UInt64) := modAux (wide (diff x y) 9) * 2013265921 + low32 x
def signed (z : UInt64) :=
  let neg : UInt64 := if 1823957850997653504 < z.toNat then 1 else 0
  if neg = 0 then z else z + 14798828371714244607

theorem diff_eq {x y : ℕ} (hx : x < q) (hy : y < aux) :
    (diff (u x) (u y)).toNat = difference x y := by
  unfold q at hx
  unfold aux at hy
  rw [diff,low32_toNat,UInt64.toNat_sub,low32_toNat,UInt64.toNat_add,
    toNat_ofNat_lt (by omega : x < 2^64),toNat_ofNat_lt (by omega : y < 2^64)]
  change (2^64-y+(x+1811939329)%2^64%2^32)%2^64%2^32 = _
  unfold difference aux
  omega

theorem combine_eq {x y : ℕ} (hx : x < q) (hy : y < aux) :
    ((combine (u x) (u y)).toNat : ℤ) = lift x y := by
  have d := diff_eq hx hy
  have hl := digit_lt x y
  unfold q at hx
  unfold aux at hl
  have hv : (modAux (wide (diff (u x) (u y)) 9)).toNat = digit x y := by
    rw [modAux_eq,wide,d,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by unfold difference; omega :
      difference x y < 2^32)]
    rfl
  rw [combine,UInt64.toNat_add,UInt64.toNat_mul,hv,low32_ofNat (by omega),
    toNat_ofNat_lt (by omega)]
  change (((digit x y * 2013265921 % 2^64 + x) % 2^64 : ℕ) : ℤ) = _
  unfold lift q
  omega

theorem signed_eq {x y : ℕ} (hx : x < q) (hy : y < aux) :
    signed (combine (u x) (u y)) = word64 (recover x y) := by
  have hv := combine_eq hx hy
  unfold signed recover q aux word64
  apply UInt64.toNat_inj.mp
  split_ifs <;> simp only [UInt64.toNat_add,UInt64.toNat_ofNat',show (1:UInt64) ≠ 0 by decide,
    ite_false,ite_true,show (14798828371714244607:UInt64).toNat = 14798828371714244607 by rfl]
    <;> omega

theorem word_add (a b : ℤ) : word64 a + word64 b = word64 (b + a) := by
  apply UInt64.toNat_inj.mp
  simp only [word64,UInt64.toNat_add,UInt64.toNat_ofNat']
  omega

theorem shift {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {ρ : SymRegs} {C : List PInstr} {src dst : Reg}
    (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu (.shr 64 true) dst [.reg src,.imm 24]))
    (x : ℤ) (hx : look ρ src = some (word64 x)) (hl : |x| < 2^63) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,word64 (x/2^24))::ρ) := by
  apply aluStep h hc hi rfl [(word64 x).toNat,24] _ rfl
  · change ofInt 64 (Lachesis.toInt 64 (word64 x).toNat / 2^24) = _
    rw [abs_lt] at hl
    unfold ofInt Lachesis.toInt word64
    simp only [UInt64.toNat_ofNat']
    split <;> omega
  · simp [TState.val,h.2.2 _ _ hx]

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

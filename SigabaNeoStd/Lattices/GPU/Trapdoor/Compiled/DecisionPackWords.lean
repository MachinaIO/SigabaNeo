import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPack

/-!
# The eleven 32-bit words of a nonnegative block sum shifted left by 208 bits
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

/-- Word `k` of the 352-bit value `v*2^208`, least significant first. -/
def limb (v : ℤ) (k : ℕ) : UInt64 := u (v * 2^208 / 2^(32*k) % 2^32).toNat

def mask (sg : UInt64) : UInt64 := sg &&& 4294967295

/-- The running sum of the six low words, whose magnitude bits are all zero. -/
def carry (sg top : UInt64) : ℕ → UInt64
  | 0 => mask sg + shrw 64 top 63
  | k+1 => shrw 64 (carry sg top k) 32 + mask sg

/-- A carry plus one sign-folded 32-bit slice of the magnitude. -/
def fold (sg k y : UInt64) : UInt64 := k + ((y ^^^ sg) &&& 4294967295)

def sum6 (x sg top : UInt64) := fold sg (shrw 64 (carry sg top 5) 32) (shl64 x 16)
def sum7 (x sg top : UInt64) := fold sg (shrw 64 (sum6 x sg top) 32) (shrw 64 x 16)
def sum8 (x h sg top : UInt64) :=
  fold sg (shrw 64 (sum7 x sg top) 32) (shrw 64 x 48 ||| shl64 h 16)
def sum9 (x h sg top : UInt64) := fold sg (shrw 64 (sum8 x h sg top) 32) (shrw 64 h 16)
def last (x h sg top : UInt64) :=
  low32 (low32 (low32 (shrw 64 h 48) ^^^ low32 sg) + low32 (shrw 64 (sum9 x h sg top) 32))

theorem shr_nat (y n : UInt64) (k : ℕ) (hk : n.toNat = k) (le : k ≤ 64) :
    (shrw 64 y n).toNat = y.toNat / 2^k := by
  rw [shrw_toNat,hk,Nat.mod_eq_of_lt y.toNat_lt,Nat.mod_eq_of_lt (by omega),
    show k.min 64 = k from Nat.min_eq_left le,Nat.shiftRight_eq_div_pow]

theorem shl_nat (y : UInt64) : (shl64 y 16).toNat = y.toNat * 2^16 % 2^64 := by
  rw [shl64,toNat_ofNat_lt (Nat.mod_lt _ (by decide)),Nat.shiftLeft_eq]
  rfl

theorem and_nat (y : UInt64) : (y &&& 4294967295).toNat = y.toNat % 2^32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod y.toNat 32

theorem fold_nat (k y : UInt64) (hk : k.toNat = 0) : (fold 0 k y).toNat = y.toNat % 2^32 := by
  rw [fold,UInt64.xor_zero,UInt64.toNat_add,and_nat,hk]
  omega

theorem carry_zero {h : UInt64} (hh : h.toNat < 2^63) (k : ℕ) : carry 0 h k = 0 := by
  apply UInt64.toNat_inj.mp
  induction k with
  | zero =>
    rw [carry,UInt64.toNat_add,shr_nat _ _ 63 rfl (by decide)]
    change (0 + h.toNat / 2^63) % 2^64 = 0
    omega
  | succ k ih =>
    rw [carry,UInt64.toNat_add,shr_nat _ _ 32 rfl (by decide),ih]
    rfl

variable {v : ℤ}

theorem high_lt (h₀ : 0 ≤ v) (h₁ : v < 2^127) : (u (hi v)).toNat < 2^63 := by
  rw [word_hi]
  unfold hi
  omega

theorem low_limb (h₀ : 0 ≤ v) (h₁ : v < 2^127) {k : ℕ} (hk : k ≤ 5) :
    low32 (carry 0 (u (hi v)) k) = limb v k := by
  rw [carry_zero (high_lt h₀ h₁)]
  apply UInt64.toNat_inj.mp
  unfold limb
  interval_cases k <;> norm_num <;> change 0 = _ <;> omega

variable {x h top : UInt64}

theorem carry_out (ht : top.toNat < 2^63) : (shrw 64 (carry 0 top 5) 32).toNat = 0 := by
  rw [shr_nat _ _ 32 rfl (by decide),carry_zero ht]
  rfl

theorem sum6_nat (ht : top.toNat < 2^63) :
    (sum6 x 0 top).toNat = x.toNat * 2^16 % 2^64 % 2^32 := by
  rw [sum6,fold_nat _ _ (carry_out ht),shl_nat]

theorem sum7_nat (ht : top.toNat < 2^63) : (sum7 x 0 top).toNat = x.toNat / 2^16 % 2^32 := by
  rw [sum7,fold_nat _ _ (by rw [shr_nat _ _ 32 rfl (by decide),sum6_nat ht]; omega),
    shr_nat _ _ 16 rfl (by decide)]

theorem sum8_nat (ht : top.toNat < 2^63) :
    (sum8 x h 0 top).toNat = (h.toNat % 2^48 * 2^16 + x.toNat / 2^48) % 2^32 := by
  have hx := x.toNat_lt
  rw [sum8,fold_nat _ _ (by rw [shr_nat _ _ 32 rfl (by decide),sum7_nat ht]; omega),
    UInt64.toNat_or,shr_nat _ _ 48 rfl (by decide),shl_nat,Nat.lor_comm,
    show h.toNat * 2^16 % 2^64 = (h.toNat % 2^48) <<< 16 by rw [Nat.shiftLeft_eq]; omega,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq]

theorem sum9_nat (ht : top.toNat < 2^63) : (sum9 x h 0 top).toNat = h.toNat / 2^16 % 2^32 := by
  rw [sum9,fold_nat _ _ (by rw [shr_nat _ _ 32 rfl (by decide),sum8_nat ht]; omega),
    shr_nat _ _ 16 rfl (by decide)]

theorem last_nat (ht : top.toNat < 2^63) : (last x h 0 top).toNat = h.toNat / 2^48 % 2^32 := by
  have e : (shrw 64 (sum9 x h 0 top) 32).toNat = 0 := by
    rw [shr_nat _ _ 32 rfl (by decide),sum9_nat ht]
    omega
  rw [last,low32_toNat,UInt64.toNat_add,low32_toNat,UInt64.toNat_xor,low32_toNat,
    low32_toNat,low32_toNat,e,shr_nat _ _ 48 rfl (by decide)]
  change ((h.toNat / 2^48 % 2^32 ^^^ 0) % 2^32 + 0) % 2^64 % 2^32 = _
  rw [Nat.xor_zero]
  omega

theorem limb6 (h₀ : 0 ≤ v) (h₁ : v < 2^127) :
    low32 (sum6 (u (lo v)) 0 (u (hi v))) = limb v 6 := by
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,sum6_nat (high_lt h₀ h₁),word_lo]
  unfold limb lo
  norm_num
  omega

theorem limb7 (h₀ : 0 ≤ v) (h₁ : v < 2^127) :
    low32 (sum7 (u (lo v)) 0 (u (hi v))) = limb v 7 := by
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,sum7_nat (high_lt h₀ h₁),word_lo]
  unfold limb lo
  norm_num
  omega

theorem limb8 (h₀ : 0 ≤ v) (h₁ : v < 2^127) :
    low32 (sum8 (u (lo v)) (u (hi v)) 0 (u (hi v))) = limb v 8 := by
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,sum8_nat (high_lt h₀ h₁),word_lo,word_hi]
  unfold limb lo hi
  norm_num
  omega

theorem limb9 (h₀ : 0 ≤ v) (h₁ : v < 2^127) :
    low32 (sum9 (u (lo v)) (u (hi v)) 0 (u (hi v))) = limb v 9 := by
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,sum9_nat (high_lt h₀ h₁),word_hi]
  unfold limb hi
  norm_num
  omega

theorem limb10 (h₀ : 0 ≤ v) (h₁ : v < 2^127) :
    last (u (lo v)) (u (hi v)) 0 (u (hi v)) = limb v 10 := by
  apply UInt64.toNat_inj.mp
  rw [last_nat (high_lt h₀ h₁),word_hi]
  unfold limb hi
  norm_num
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

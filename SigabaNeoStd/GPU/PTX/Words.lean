import SigabaNeoStd.GPU.PTX.Bytes
import SigabaNeoStd.GPU.PTX.ArithmeticLimb

/-! Exact 64-bit modular word operations. -/

namespace PtxSym

/-! ## 1. Shared 64-bit modular arithmetic helpers -/

theorem toNat_ofNat_lt {n : ℕ} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem mul128_eq_remU128Norm_md {q : ℕ} (hq3 : 3 ≤ q) (h2q : 2 * q ≤ 2 ^ 64)
    {a c : ℕ} (ha : a < q) (hc : c < q) :
    let mp := modNormParams q
    let prodLo := UInt64.ofNat (c * a)
    let prodHi := UInt64.ofNat (c * a / 2 ^ 64)
    let u0 := UInt64.ofNat (prodLo.toNat * mp.pow2s.toNat)
    let u1 := prodHi * mp.pow2s + UInt64.ofNat (prodLo.toNat * mp.pow2s.toNat / 2 ^ 64)
    remU128NormLimb u1 u0 mp.s mp.d mp.v = UInt64.ofNat (a * c % q) := by
  dsimp only
  set mp := modNormParams q
  set prodLo := UInt64.ofNat (c * a)
  set prodHi := UInt64.ofNat (c * a / 2 ^ 64)
  have hca_lt : c * a < 2 ^ 128 := by
    have : c < 2 ^ 64 := by omega
    have : a < 2 ^ 64 := by omega
    nlinarith
  have hprodHi_lt : c * a / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hca_lt (by decide))
  have hLimb := remU128Norm_limb_eq prodHi prodLo mp.pow2s mp.s mp.d mp.v
  dsimp only at hLimb
  rw [hLimb]
  have hComb : prodHi.toNat * 2 ^ 64 + prodLo.toNat = c * a := by
    rw [toNat_ofNat_lt hprodHi_lt, UInt64.toNat_ofNat', Nat.mul_comm _ (2 ^ 64)]
    exact Nat.div_add_mod (c * a) (2 ^ 64)
  have hU : prodHi.toNat * 2 ^ 64 + prodLo.toNat < q * 2 ^ 63 := by
    rw [hComb]
    have : a < 2 ^ 63 := by omega
    nlinarith
  have hSpec := remU128Norm_spec hq3 h2q prodHi prodLo hU
  dsimp only at hSpec
  apply UInt64.toNat_inj.mp
  rw [hSpec, hComb, Nat.mul_comm c a,
    toNat_ofNat_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))]

/-- Single 64-bit word `x` reduced via `remU128NormLimb` with `(pow2s, s, d, v)`. -/
def remWord64 (pow2s s d v x : UInt64) : UInt64 :=
  remU128NormLimb
    (UInt64.ofNat (x.toNat * pow2s.toNat / 2 ^ 64))
    (x * pow2s) s d v

/-- Product of two 64-bit words `a * b` reduced via `remU128NormLimb` with `(pow2s, s, d, v)`. -/
def mulRemWord64 (pow2s s d v a b : UInt64) : UInt64 :=
  let pLo := a * b
  let pHi := UInt64.ofNat (a.toNat * b.toNat / 2 ^ 64)
  let u0 := pLo * pow2s
  let u1 := pHi * pow2s + UInt64.ofNat (pLo.toNat * pow2s.toNat / 2 ^ 64)
  remU128NormLimb u1 u0 s d v

theorem remWord64_eq_mod {q : ℕ} (hq3 : 3 ≤ q) (h2q : 2 * q ≤ 2 ^ 64) (x : UInt64) :
    let mp := modNormParams q
    remWord64 mp.pow2s mp.s mp.d mp.v x = UInt64.ofNat (x.toNat % q) := by
  dsimp only
  set mp := modNormParams q
  unfold remWord64
  have hlo : x * mp.pow2s = UInt64.ofNat (x.toNat * mp.pow2s.toNat) := by
    rw [UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
  have hhi : UInt64.ofNat (x.toNat * mp.pow2s.toNat / 2 ^ 64) =
      (0 : UInt64) * mp.pow2s + UInt64.ofNat (x.toNat * mp.pow2s.toNat / 2 ^ 64) := by
    rw [UInt64.zero_mul, UInt64.zero_add]
  rw [hlo, hhi, remU128Norm_limb_eq]
  apply UInt64.toNat_inj.mp
  have hU : (0 : UInt64).toNat * 2 ^ 64 + x.toNat < q * 2 ^ 63 := by
    have := x.toNat_lt
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0, Nat.zero_mul, Nat.zero_add]
    have h3 : 2 ^ 64 < 3 * 2 ^ 63 := by norm_num
    nlinarith
  have hspec := remU128Norm_spec hq3 h2q 0 x hU
  dsimp only at hspec
  rw [hspec, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add,
    toNat_ofNat_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))]

theorem mulRemWord64_eq_mod {q : ℕ} (hq3 : 3 ≤ q) (h2q : 2 * q ≤ 2 ^ 64)
    {a b : ℕ} (ha : a < q) (hb : b < q) :
    let mp := modNormParams q
    mulRemWord64 mp.pow2s mp.s mp.d mp.v (UInt64.ofNat a) (UInt64.ofNat b) =
      UInt64.ofNat ((a * b) % q) := by
  dsimp only
  set mp := modNormParams q
  unfold mulRemWord64
  dsimp only
  have ha64 : a < 2 ^ 64 := by omega
  have hb64 : b < 2 ^ 64 := by omega
  have hmul : UInt64.ofNat a * UInt64.ofNat b = UInt64.ofNat (a * b) := (UInt64.ofNat_mul a b).symm
  have hu0 : UInt64.ofNat (a * b) * mp.pow2s =
      UInt64.ofNat ((UInt64.ofNat (a * b)).toNat * mp.pow2s.toNat) := by
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_mul, UInt64.toNat_ofNat']
  rw [hmul, hu0, toNat_ofNat_lt ha64, toNat_ofNat_lt hb64]
  have h := mul128_eq_remU128Norm_md hq3 h2q hb ha
  rw [Nat.mul_comm b a] at h
  simpa [mp] using h

theorem modAddWord_eq {q a b : ℕ} (h2q : 2 * q ≤ 2 ^ 64) (ha : a < q) (hb : b < q) :
    let s := UInt64.ofNat a + UInt64.ofNat b
    s - (if s.toNat < (UInt64.ofNat q).toNat then 0 else UInt64.ofNat q) =
      UInt64.ofNat ((a + b) % q) := by
  dsimp only
  apply UInt64.toNat_inj.mp
  have hq64 : q < 2 ^ 64 := by omega
  have ha64 : a < 2 ^ 64 := by omega
  have hb64 : b < 2 ^ 64 := by omega
  have hsTo : (UInt64.ofNat a + UInt64.ofNat b).toNat = a + b := by
    rw [UInt64.toNat_add, toNat_ofNat_lt ha64, toNat_ofNat_lt hb64, Nat.mod_eq_of_lt (by omega)]
  have hqTo : (UInt64.ofNat q).toNat = q := toNat_ofNat_lt hq64
  rw [hsTo, hqTo, toNat_ofNat_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))]
  split_ifs with hlt
  · rw [UInt64.sub_zero, hsTo, Nat.mod_eq_of_lt hlt]
  · rw [UInt64.toNat_sub, hsTo, hqTo]
    have h1 : 2 ^ 64 - q + (a + b) = (a + b - q) + 2 ^ 64 := by omega
    have h2 : a + b = (a + b - q) + q := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

theorem modSubWord_eq {q a b : ℕ} (h2q : 2 * q ≤ 2 ^ 64) (ha : a < q) (hb : b < q) :
    (UInt64.ofNat a - UInt64.ofNat b) +
      (if (UInt64.ofNat a).toNat < (UInt64.ofNat b).toNat then UInt64.ofNat q else 0) =
      UInt64.ofNat ((a + q - b) % q) := by
  apply UInt64.toNat_inj.mp
  have hq64 : q < 2 ^ 64 := by omega
  have ha64 : a < 2 ^ 64 := by omega
  have hb64 : b < 2 ^ 64 := by omega
  have haTo : (UInt64.ofNat a).toNat = a := toNat_ofNat_lt ha64
  have hbTo : (UInt64.ofNat b).toNat = b := toNat_ofNat_lt hb64
  have hqTo : (UInt64.ofNat q).toNat = q := toNat_ofNat_lt hq64
  rw [haTo, hbTo, toNat_ofNat_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))]
  split_ifs with hlt
  · rw [UInt64.toNat_add, UInt64.toNat_sub, haTo, hbTo, hqTo]
    have h1 : (2 ^ 64 - b + a) % 2 ^ 64 = 2 ^ 64 - b + a := Nat.mod_eq_of_lt (by omega)
    have h2 : 2 ^ 64 - b + a + q = (a + q - b) + 2 ^ 64 := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [UInt64.add_zero, UInt64.toNat_sub, haTo, hbTo]
    have h1 : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
    have h2 : a + q - b = (a - b) + q := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end PtxSym

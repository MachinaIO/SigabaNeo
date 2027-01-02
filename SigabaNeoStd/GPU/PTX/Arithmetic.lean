import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! Normalized Granlund-Montgomery division for 128-bit dividends
and 64-bit divisors. The RNS kernels use the precomputed parameters to
reduce products without a division instruction. -/

namespace PtxSym


/-- Precomputed normalized Granlund-Montgomery parameters `(pow2s, s, d, v)` for any modulus `q`
with `3 ≤ q ≤ 2^63` (`2 * q ≤ 2^64`). -/
structure ModNormParams where
  pow2s : UInt64
  s     : UInt64
  d     : UInt64
  v     : UInt64
  deriving DecidableEq, Repr

def modNormParams (q : ℕ) : ModNormParams :=
  let sNat := 64 - Nat.size q
  let pow2sNat := 2 ^ sNat
  let dNat := q * pow2sNat
  let vNat := if dNat = 0 then 0 else ((2 ^ 128 - 1) / dNat) - 2 ^ 64
  { pow2s := UInt64.ofNat pow2sNat
    s := UInt64.ofNat sNat
    d := UInt64.ofNat dNat
    v := UInt64.ofNat vNat }

theorem modNormParams_spec {q : ℕ} (hq3 : 3 ≤ q) (hqHi : 2 * q ≤ 2 ^ 64) :
    let mp := modNormParams q
    mp.s.toNat = 64 - Nat.size q ∧
    mp.s.toNat ≤ 62 ∧
    mp.pow2s.toNat = 2 ^ mp.s.toNat ∧
    mp.d.toNat = q * 2 ^ mp.s.toNat ∧
    2 ^ 63 ≤ mp.d.toNat ∧ mp.d.toNat < 2 ^ 64 ∧
    (2 ^ 64 + mp.v.toNat) * mp.d.toNat ≤ 2 ^ 128 - 1 ∧
    2 ^ 128 ≤ (2 ^ 64 + mp.v.toNat + 1) * mp.d.toNat := by
  have hszLo : 2 ≤ Nat.size q := by
    have : 2 ^ 1 ≤ q := by omega
    have hlt : ¬ q < 2 ^ 1 := by omega
    by_contra h
    have hle : Nat.size q ≤ 1 := by omega
    exact hlt (lt_of_lt_of_le (Nat.lt_size_self q) (Nat.pow_le_pow_right (by decide) hle))
  have hszHi : Nat.size q ≤ 64 := by
    apply Nat.size_le.mpr
    omega
  have hsLe : 64 - Nat.size q ≤ 62 := by omega
  have hsLt64 : 64 - Nat.size q < 2 ^ 64 := by omega
  have hpowLt : 2 ^ (64 - Nat.size q) < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hqLo : 2 ^ (Nat.size q - 1) ≤ q := by
    by_contra h
    have hlt : q < 2 ^ (Nat.size q - 1) := Nat.lt_of_not_ge h
    have := Nat.size_le.mpr hlt
    omega
  have hqLt : q < 2 ^ Nat.size q := Nat.lt_size_self q
  have hdLo : 2 ^ 63 ≤ q * 2 ^ (64 - Nat.size q) := by
    calc 2 ^ 63 = 2 ^ (Nat.size q - 1) * 2 ^ (64 - Nat.size q) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ q * 2 ^ (64 - Nat.size q) := Nat.mul_le_mul_right _ hqLo
  have hdHi : q * 2 ^ (64 - Nat.size q) < 2 ^ 64 := by
    calc q * 2 ^ (64 - Nat.size q) < 2 ^ Nat.size q * 2 ^ (64 - Nat.size q) :=
          Nat.mul_lt_mul_of_pos_right hqLt (by positivity)
      _ = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  set dNat := q * 2 ^ (64 - Nat.size q)
  have hdPos : 0 < dNat := by omega
  have hdNe : dNat ≠ 0 := hdPos.ne'
  have hdivLo : 2 ^ 64 ≤ (2 ^ 128 - 1) / dNat := by
    rw [Nat.le_div_iff_mul_le hdPos]
    have : dNat ≤ 2 ^ 64 - 1 := by omega
    calc 2 ^ 64 * dNat ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ this
      _ ≤ 2 ^ 128 - 1 := by norm_num
  have hdivHi : (2 ^ 128 - 1) / dNat < 2 ^ 65 := by
    rw [Nat.div_lt_iff_lt_mul hdPos]
    calc 2 ^ 128 - 1 < 2 ^ 65 * 2 ^ 63 := by norm_num
      _ ≤ 2 ^ 65 * dNat := Nat.mul_le_mul_left _ hdLo
  have hvLt : (2 ^ 128 - 1) / dNat - 2 ^ 64 < 2 ^ 64 := by omega
  have hsEq : (modNormParams q).s.toNat = 64 - Nat.size q := by
    unfold modNormParams; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hsLt64]
  have hpowEq : (modNormParams q).pow2s.toNat = 2 ^ (64 - Nat.size q) := by
    unfold modNormParams; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpowLt]
  have hdEq : (modNormParams q).d.toNat = dNat := by
    unfold modNormParams; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hdHi]
  have hvEq : (modNormParams q).v.toNat = (2 ^ 128 - 1) / dNat - 2 ^ 64 := by
    unfold modNormParams; dsimp only; rw [ite_eq_right hdNe, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hvLt]
  refine ⟨hsEq, by omega, by rw [hsEq]; exact hpowEq, by rw [hsEq]; exact hdEq,
    by rw [hdEq]; exact hdLo, by rw [hdEq]; exact hdHi, ?_, ?_⟩
  · rw [hdEq, hvEq, show 2 ^ 64 + ((2 ^ 128 - 1) / dNat - 2 ^ 64) = (2 ^ 128 - 1) / dNat by omega]
    exact Nat.div_mul_le_self (2 ^ 128 - 1) dNat
  · rw [hdEq, hvEq, show 2 ^ 64 + ((2 ^ 128 - 1) / dNat - 2 ^ 64) + 1 = (2 ^ 128 - 1) / dNat + 1 by omega]
    have hrem := Nat.div_add_mod (2 ^ 128 - 1) dNat
    have hlt := Nat.mod_lt (2 ^ 128 - 1) hdPos
    rw [add_mul, one_mul, mul_comm ((2 ^ 128 - 1) / dNat) dNat]
    omega

/-- Pure `UInt64` mirror of both Rust `rem_u128_norm` and CUDA `rem_u128_norm`. -/
def remU128Norm (uHi uLo pow2s s d v : UInt64) : UInt64 :=
  let loProd := uLo.toNat * pow2s.toNat
  let u0 := UInt64.ofNat loProd
  let u1 := uHi * pow2s + UInt64.ofNat (loProd / 2 ^ 64)
  let qv := u1.toNat * v.toNat + u0.toNat
  let qEst := UInt64.ofNat (qv / 2 ^ 64) + u1
  let qd := qEst.toNat * d.toNat
  let u := u1.toNat * 2 ^ 64 + u0.toNat
  let r0 := (u + 2 ^ 128 - qd % 2 ^ 128) % 2 ^ 128
  let r1 := if d.toNat ≤ r0 then r0 - d.toNat else r0
  let r2 := if d.toNat ≤ r1 then r1 - d.toNat else r1
  UInt64.ofNat r2 >>> (s &&& 63)

/-- Exact mathematical correctness of `remU128Norm` for ANY `3 ≤ q ≤ 2^63` and ANY
128-bit dividend `U = uHi * 2^64 + uLo < q * 2^63` (covering `a * b` with `a, b < q`,
`xm * tInvM + hM` with `xm, tInvM < M`, and `a < 2^64` with `uHi = 0`!). -/
theorem remU128Norm_spec {q : ℕ} (hq3 : 3 ≤ q) (hqHi : 2 * q ≤ 2 ^ 64)
    (uHi uLo : UInt64) (hU : uHi.toNat * 2 ^ 64 + uLo.toNat < q * 2 ^ 63) :
    let mp := modNormParams q
    (remU128Norm uHi uLo mp.pow2s mp.s mp.d mp.v).toNat =
      (uHi.toNat * 2 ^ 64 + uLo.toNat) % q := by
  obtain ⟨hsEq, hsLe, hpowEq, hdEq, hdLo, hdHi, hvdLe, hvdGe⟩ := modNormParams_spec hq3 hqHi
  set mp := modNormParams q
  set s := mp.s.toNat
  set d := mp.d.toNat
  set v := mp.v.toNat
  set U := uHi.toNat * 2 ^ 64 + uLo.toNat
  have hpowPos : 0 < 2 ^ s := by positivity
  have hUs : U * 2 ^ s < d * 2 ^ 63 := by
    calc U * 2 ^ s < (q * 2 ^ 63) * 2 ^ s := Nat.mul_lt_mul_of_pos_right hU hpowPos
      _ = (q * 2 ^ s) * 2 ^ 63 := by ring
      _ = d * 2 ^ 63 := by rw [← hdEq]
  have hUs128 : U * 2 ^ s < 2 ^ 128 := by
    calc U * 2 ^ s < d * 2 ^ 63 := hUs
      _ < 2 ^ 64 * 2 ^ 63 := Nat.mul_lt_mul_of_pos_right hdHi (by positivity)
      _ < 2 ^ 128 := by norm_num
  have hloProd_eq : uLo.toNat * mp.pow2s.toNat = uLo.toNat * 2 ^ s := by rw [hpowEq]
  have hu0_eq : (UInt64.ofNat (uLo.toNat * mp.pow2s.toNat)).toNat = (uLo.toNat * 2 ^ s) % 2 ^ 64 := by
    rw [hloProd_eq, UInt64.toNat_ofNat']
  have hu1_nat : uHi.toNat * 2 ^ s + (uLo.toNat * 2 ^ s) / 2 ^ 64 = (U * 2 ^ s) / 2 ^ 64 := by
    have hsplit : U * 2 ^ s = 2 ^ 64 * (uHi.toNat * 2 ^ s) + uLo.toNat * 2 ^ s := by
      dsimp only [U]; ring
    rw [hsplit, Nat.mul_add_div (by positivity : 0 < 2 ^ 64)]
  have hu1_lt_d : (U * 2 ^ s) / 2 ^ 64 < d := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 64)]
    calc U * 2 ^ s < d * 2 ^ 63 := hUs
      _ ≤ d * 2 ^ 64 := Nat.mul_le_mul_left d (by norm_num)
  have hu1_lt64 : (U * 2 ^ s) / 2 ^ 64 < 2 ^ 64 := lt_trans hu1_lt_d hdHi
  have huHi_mul_lt : uHi.toNat * 2 ^ s < 2 ^ 64 := by omega
  have hu1_eq : (uHi * mp.pow2s + UInt64.ofNat (uLo.toNat * mp.pow2s.toNat / 2 ^ 64)).toNat =
      (U * 2 ^ s) / 2 ^ 64 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, hpowEq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt huHi_mul_lt,
      Nat.mod_eq_of_lt (show (uLo.toNat * 2 ^ s) / 2 ^ 64 < 2 ^ 64 by omega),
      hu1_nat, Nat.mod_eq_of_lt hu1_lt64]
  set u1 := (U * 2 ^ s) / 2 ^ 64
  set u0 := (uLo.toNat * 2 ^ s) % 2 ^ 64
  have hu_recombine : u1 * 2 ^ 64 + u0 = U * 2 ^ s := by
    have hsplit : U * 2 ^ s = (uHi.toNat * 2 ^ s) * 2 ^ 64 + uLo.toNat * 2 ^ s := by
      dsimp only [U]; ring
    have hmod := Nat.div_add_mod (uLo.toNat * 2 ^ s) (2 ^ 64)
    have : u1 = uHi.toNat * 2 ^ s + (uLo.toNat * 2 ^ s) / 2 ^ 64 := hu1_nat.symm
    dsimp only [u0]; nlinarith
  have hu0_lt64 : u0 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hqv_div_lt : (u1 * v + u0) / 2 ^ 64 + u1 < 2 ^ 64 := by
    have hdiv : ((u1 * v + u0) / 2 ^ 64 + u1) * 2 ^ 64 ≤ u1 * (2 ^ 64 + v) + u0 := by
      have h0 := Nat.div_mul_le_self (u1 * v + u0) (2 ^ 64)
      calc ((u1 * v + u0) / 2 ^ 64 + u1) * 2 ^ 64
          = (u1 * v + u0) / 2 ^ 64 * 2 ^ 64 + u1 * 2 ^ 64 := by ring
        _ ≤ (u1 * v + u0) + u1 * 2 ^ 64 := Nat.add_le_add_right h0 _
        _ = u1 * (2 ^ 64 + v) + u0 := by ring
    have hq_d : ((u1 * v + u0) / 2 ^ 64 + u1) * d ≤ U * 2 ^ s := by
      have h1 : ((u1 * v + u0) / 2 ^ 64 + u1) * 2 ^ 64 * d ≤ (u1 * (2 ^ 64 + v) + u0) * d :=
        Nat.mul_le_mul_right d hdiv
      have ha : u1 * ((2 ^ 64 + v) * d) ≤ u1 * (2 ^ 128 - 1) := Nat.mul_le_mul_left u1 hvdLe
      have hb : u0 * d ≤ u0 * (2 ^ 64 - 1) := Nat.mul_le_mul_left u0 (by omega)
      have h2 : (u1 * (2 ^ 64 + v) + u0) * d ≤ u1 * (2 ^ 128 - 1) + u0 * (2 ^ 64 - 1) := by
        calc (u1 * (2 ^ 64 + v) + u0) * d = u1 * ((2 ^ 64 + v) * d) + u0 * d := by ring
          _ ≤ u1 * (2 ^ 128 - 1) + u0 * (2 ^ 64 - 1) := Nat.add_le_add ha hb
      have h3 : u1 * (2 ^ 128 - 1) + u0 * (2 ^ 64 - 1) ≤ (U * 2 ^ s) * 2 ^ 64 := by
        have h3a : u1 * (2 ^ 128 - 1) ≤ u1 * 2 ^ 128 := Nat.mul_le_mul_left u1 (by omega)
        have h3b : u0 * (2 ^ 64 - 1) ≤ u0 * 2 ^ 64 := Nat.mul_le_mul_left u0 (by omega)
        calc u1 * (2 ^ 128 - 1) + u0 * (2 ^ 64 - 1) ≤ u1 * 2 ^ 128 + u0 * 2 ^ 64 := Nat.add_le_add h3a h3b
          _ = (u1 * 2 ^ 64 + u0) * 2 ^ 64 := by ring
          _ = (U * 2 ^ s) * 2 ^ 64 := by rw [hu_recombine]
      have h4 : ((u1 * v + u0) / 2 ^ 64 + u1) * d * 2 ^ 64 ≤ (U * 2 ^ s) * 2 ^ 64 := by
        calc ((u1 * v + u0) / 2 ^ 64 + u1) * d * 2 ^ 64
            = ((u1 * v + u0) / 2 ^ 64 + u1) * 2 ^ 64 * d := by ring
          _ ≤ (U * 2 ^ s) * 2 ^ 64 := le_trans h1 (le_trans h2 h3)
      exact Nat.le_of_mul_le_mul_right h4 (by positivity)
    have hlt : ((u1 * v + u0) / 2 ^ 64 + u1) * d < 2 ^ 64 * d := by
      calc ((u1 * v + u0) / 2 ^ 64 + u1) * d ≤ U * 2 ^ s := hq_d
        _ < d * 2 ^ 63 := hUs
        _ ≤ d * 2 ^ 64 := Nat.mul_le_mul_left d (by norm_num)
        _ = 2 ^ 64 * d := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  set qEst := (u1 * v + u0) / 2 ^ 64 + u1
  have hqEst_d_le : qEst * d ≤ U * 2 ^ s := by
    have hdiv : qEst * 2 ^ 64 ≤ u1 * (2 ^ 64 + v) + u0 := by
      have h0 := Nat.div_mul_le_self (u1 * v + u0) (2 ^ 64)
      calc qEst * 2 ^ 64 = (u1 * v + u0) / 2 ^ 64 * 2 ^ 64 + u1 * 2 ^ 64 := by dsimp only [qEst]; ring
        _ ≤ (u1 * v + u0) + u1 * 2 ^ 64 := Nat.add_le_add_right h0 _
        _ = u1 * (2 ^ 64 + v) + u0 := by ring
    have h1 : qEst * 2 ^ 64 * d ≤ (u1 * (2 ^ 64 + v) + u0) * d := Nat.mul_le_mul_right d hdiv
    have ha : u1 * ((2 ^ 64 + v) * d) ≤ u1 * (2 ^ 128 - 1) := Nat.mul_le_mul_left u1 hvdLe
    have hb : u0 * d ≤ u0 * (2 ^ 64 - 1) := Nat.mul_le_mul_left u0 (by omega)
    have h2 : (u1 * (2 ^ 64 + v) + u0) * d ≤ u1 * (2 ^ 128 - 1) + u0 * (2 ^ 64 - 1) := by
      calc (u1 * (2 ^ 64 + v) + u0) * d = u1 * ((2 ^ 64 + v) * d) + u0 * d := by ring
        _ ≤ u1 * (2 ^ 128 - 1) + u0 * (2 ^ 64 - 1) := Nat.add_le_add ha hb
    have h3 : u1 * (2 ^ 128 - 1) + u0 * (2 ^ 64 - 1) ≤ (U * 2 ^ s) * 2 ^ 64 := by
      calc u1 * (2 ^ 128 - 1) + u0 * (2 ^ 64 - 1)
          ≤ u1 * 2 ^ 128 + u0 * 2 ^ 64 :=
            Nat.add_le_add (Nat.mul_le_mul_left u1 (by omega)) (Nat.mul_le_mul_left u0 (by omega))
        _ = (u1 * 2 ^ 64 + u0) * 2 ^ 64 := by ring
        _ = (U * 2 ^ s) * 2 ^ 64 := by rw [hu_recombine]
    have h4 : qEst * d * 2 ^ 64 ≤ (U * 2 ^ s) * 2 ^ 64 := by
      calc qEst * d * 2 ^ 64 = qEst * 2 ^ 64 * d := by ring
        _ ≤ (U * 2 ^ s) * 2 ^ 64 := le_trans h1 (le_trans h2 h3)
    exact Nat.le_of_mul_le_mul_right h4 (by positivity)
  have hrem_lt_3d : U * 2 ^ s - qEst * d < 3 * d := by
    have hdiv_gt : u1 * (2 ^ 64 + v) + u0 < (qEst + 1) * 2 ^ 64 := by
      have hmod := Nat.div_add_mod (u1 * v + u0) (2 ^ 64)
      have hlt := Nat.mod_lt (u1 * v + u0) (by positivity : 0 < 2 ^ 64)
      have hq : qEst * 2 ^ 64 + (u1 * v + u0) % 2 ^ 64 = u1 * (2 ^ 64 + v) + u0 := by
        dsimp only [qEst]; rw [add_mul, mul_comm ((u1 * v + u0) / 2 ^ 64) (2 ^ 64)]
        calc 2 ^ 64 * ((u1 * v + u0) / 2 ^ 64) + u1 * 2 ^ 64 + (u1 * v + u0) % 2 ^ 64
            = (2 ^ 64 * ((u1 * v + u0) / 2 ^ 64) + (u1 * v + u0) % 2 ^ 64) + u1 * 2 ^ 64 := by ring
          _ = (u1 * v + u0) + u1 * 2 ^ 64 := by rw [hmod]
          _ = u1 * (2 ^ 64 + v) + u0 := by ring
      calc u1 * (2 ^ 64 + v) + u0 = qEst * 2 ^ 64 + (u1 * v + u0) % 2 ^ 64 := hq.symm
        _ < qEst * 2 ^ 64 + 2 ^ 64 := Nat.add_lt_add_left hlt _
        _ = (qEst + 1) * 2 ^ 64 := by ring
    have hmul_gt : (u1 * (2 ^ 64 + v) + u0) * d < (qEst + 1) * 2 ^ 64 * d :=
      Nat.mul_lt_mul_of_pos_right hdiv_gt (by omega)
    have hlow : u1 * (2 ^ 128 - d) ≤ u1 * ((2 ^ 64 + v) * d) := by
      apply Nat.mul_le_mul_left
      have : (2 ^ 64 + v + 1) * d = (2 ^ 64 + v) * d + d := by ring
      omega
    have hbound : (U * 2 ^ s) * 2 ^ 64 < (qEst + 3) * d * 2 ^ 64 := by
      have h1 : u1 * d < d * 2 ^ 64 :=
        lt_trans (Nat.mul_lt_mul_of_pos_right hu1_lt_d (by omega))
          (Nat.mul_lt_mul_of_pos_left hdHi (by omega))
      have h2 : u0 * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      have h2' : (2 ^ 64 - 1) * 2 ^ 64 < 2 * d * 2 ^ 64 := by
        have h2d : 2 ^ 64 - 1 < 2 * d := by omega
        exact Nat.mul_lt_mul_of_pos_right h2d (by positivity)
      have h3 : u1 * 2 ^ 128 = u1 * (2 ^ 128 - d) + u1 * d := by
        have hd128 : d ≤ 2 ^ 128 := by omega
        rw [Nat.mul_sub, Nat.sub_add_cancel (Nat.mul_le_mul_left u1 hd128)]
      have h4 : u1 * (2 ^ 128 - d) ≤ (u1 * (2 ^ 64 + v) + u0) * d := by
        calc u1 * (2 ^ 128 - d) ≤ u1 * ((2 ^ 64 + v) * d) := hlow
          _ ≤ u1 * ((2 ^ 64 + v) * d) + u0 * d := Nat.le_add_right _ _
          _ = (u1 * (2 ^ 64 + v) + u0) * d := by ring
      have h5 : u1 * (2 ^ 128 - d) < (qEst + 1) * d * 2 ^ 64 := by
        calc u1 * (2 ^ 128 - d) ≤ (u1 * (2 ^ 64 + v) + u0) * d := h4
          _ < (qEst + 1) * 2 ^ 64 * d := hmul_gt
          _ = (qEst + 1) * d * 2 ^ 64 := by ring
      have h6 : u1 * 2 ^ 128 + u0 * 2 ^ 64 = (U * 2 ^ s) * 2 ^ 64 := by
        rw [← hu_recombine]; ring
      -- Wait: `u1 * d < d * 2^64` and `u0 * 2^64 < 2 * d * 2^64`, Wait: we only get `+ 3`?
      -- Even sharper: `u1 * d + u0 * 2^64 < d * 2^64 + d * 2^64`? Wait: `u0 < 2^64 ≤ 2*d`, so `u0 * 2^64 < 2*d*2^64`,
      -- wait: `u1 * d + u0 * 2^64` could be up to `3 * d * 2^64`? Let's bound `u0 * (2^64 - d) < d * 2^64`!
      -- Notice `u0 * d` was ALREADY included in `(u1 * (2^64 + v) + u0) * d`!!
      have h4' : u1 * (2 ^ 128 - d) + u0 * d ≤ (u1 * (2 ^ 64 + v) + u0) * d := by
        calc u1 * (2 ^ 128 - d) + u0 * d ≤ u1 * ((2 ^ 64 + v) * d) + u0 * d := Nat.add_le_add_right hlow _
          _ = (u1 * (2 ^ 64 + v) + u0) * d := by ring
      have h5' : u1 * (2 ^ 128 - d) + u0 * d < (qEst + 1) * d * 2 ^ 64 := by
        calc u1 * (2 ^ 128 - d) + u0 * d ≤ (u1 * (2 ^ 64 + v) + u0) * d := h4'
          _ < (qEst + 1) * 2 ^ 64 * d := hmul_gt
          _ = (qEst + 1) * d * 2 ^ 64 := by ring
      have hu0_rem : u0 * (2 ^ 64 - d) < d * 2 ^ 64 := by
        have h2d : 2 ^ 64 - d ≤ d := by omega
        calc u0 * (2 ^ 64 - d) ≤ u0 * d := Nat.mul_le_mul_left u0 h2d
          _ < 2 ^ 64 * d := Nat.mul_lt_mul_of_pos_right hu0_lt64 (by omega)
          _ = d * 2 ^ 64 := by ring
      have hu0_split : u0 * 2 ^ 64 = u0 * d + u0 * (2 ^ 64 - d) := by
        have hd64 : d ≤ 2 ^ 64 := by omega
        rw [Nat.mul_sub, Nat.add_sub_of_le (Nat.mul_le_mul_left u0 hd64)]
      calc (U * 2 ^ s) * 2 ^ 64 = u1 * 2 ^ 128 + u0 * 2 ^ 64 := h6.symm
        _ = (u1 * (2 ^ 128 - d) + u0 * d) + u1 * d + u0 * (2 ^ 64 - d) := by rw [h3, hu0_split]; ring
        _ < (qEst + 1) * d * 2 ^ 64 + d * 2 ^ 64 + d * 2 ^ 64 :=
            Nat.add_lt_add (Nat.add_lt_add h5' h1) hu0_rem
        _ = (qEst + 3) * d * 2 ^ 64 := by ring
    have hlt3 : U * 2 ^ s < (qEst + 3) * d :=
      Nat.lt_of_mul_lt_mul_right hbound
    rw [add_mul qEst 3 d] at hlt3
    exact Nat.sub_lt_left_of_lt_add hqEst_d_le hlt3
  have hqEst_eq : (UInt64.ofNat (((uHi * mp.pow2s + UInt64.ofNat (uLo.toNat * mp.pow2s.toNat / 2 ^ 64)).toNat *
      mp.v.toNat + (UInt64.ofNat (uLo.toNat * mp.pow2s.toNat)).toNat) / 2 ^ 64) +
      (uHi * mp.pow2s + UInt64.ofNat (uLo.toNat * mp.pow2s.toNat / 2 ^ 64))).toNat = qEst := by
    rw [UInt64.toNat_add, hu1_eq, hu0_eq, UInt64.toNat_ofNat']
    have hdivLt : (u1 * v + u0) / 2 ^ 64 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hdivLt, Nat.mod_eq_of_lt hqv_div_lt]
  have hqd_lt : qEst * d < 2 ^ 128 := lt_of_le_of_lt hqEst_d_le hUs128
  have hr0_eq : (u1 * 2 ^ 64 + u0 + 2 ^ 128 - qEst * d % 2 ^ 128) % 2 ^ 128 = U * 2 ^ s - qEst * d := by
    rw [hu_recombine, Nat.mod_eq_of_lt hqd_lt]
    have hsub : U * 2 ^ s + 2 ^ 128 - qEst * d = (U * 2 ^ s - qEst * d) + 2 ^ 128 := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  set r0 := U * 2 ^ s - qEst * d
  set r1 := if d ≤ r0 then r0 - d else r0
  set r2 := if d ≤ r1 then r1 - d else r1
  have hr2_lt : r2 < d := by
    dsimp only [r2, r1]
    split_ifs <;> omega
  have hr2_eq : r2 = (U * 2 ^ s) % d := by
    have hmod0 : r0 % d = (U * 2 ^ s) % d := by
      have : U * 2 ^ s = r0 + d * qEst := by dsimp only [r0]; rw [mul_comm d qEst]; omega
      rw [this, Nat.add_mul_mod_self_left]
    have hmod1 : r1 % d = r0 % d := by
      dsimp only [r1]; split_ifs with h1
      · have : r0 = (r0 - d) + d := by omega
        conv_rhs => rw [this]
        rw [Nat.add_mod_right]
      · rfl
    have hmod2 : r2 % d = r1 % d := by
      dsimp only [r2]; split_ifs with h2
      · have : r1 = (r1 - d) + d := by omega
        conv_rhs => rw [this]
        rw [Nat.add_mod_right]
      · rfl
    rw [← Nat.mod_eq_of_lt hr2_lt, hmod2, hmod1, hmod0]
  have hr2_shift : r2 / 2 ^ s = U % q := by
    rw [hr2_eq, hdEq, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ hpowPos]
  have hr2_lt64 : r2 < 2 ^ 64 := lt_trans hr2_lt hdHi
  have hmask : (mp.s &&& 63).toNat = s := by
    have hlt64 : s < 64 := by omega
    have hbv : (mp.s &&& 63).toNat = s % 64 := by
      rw [UInt64.toNat_and]
      change s &&& 63 = s % 64
      exact Nat.and_two_pow_sub_one_eq_mod s 6
    rw [hbv, Nat.mod_eq_of_lt hlt64]
  unfold remU128Norm
  dsimp only
  rw [hqEst_eq, hu1_eq, hu0_eq, hr0_eq]
  change (UInt64.ofNat r2 >>> (mp.s &&& 63)).toNat = U % q
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hr2_lt64, hmask,
    Nat.mod_eq_of_lt (show s < 64 by omega), Nat.shiftRight_eq_div_pow]
  exact hr2_shift

end PtxSym

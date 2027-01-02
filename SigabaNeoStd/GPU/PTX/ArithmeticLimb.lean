import SigabaNeoStd.GPU.PTX.Arithmetic

/-! The 64-bit limb operations used in CUDA compute the normalized
remainder for arbitrary word inputs. The proof tracks high products,
borrows and carries explicitly. -/

namespace PtxSym


/-- Exact 64-bit limb-by-limb normalized remainder step used by the PTX kernels. -/
def remU128NormLimb (u1 u0 s d v : UInt64) : UInt64 :=
  let qLo := UInt64.ofNat (u1.toNat * v.toNat)
  let qHi := UInt64.ofNat (u1.toNat * v.toNat / 2 ^ 64)
  let sumLo := qLo + u0
  let carry : UInt64 := if sumLo.toNat < qLo.toNat then 1 else 0
  let qEst := qHi + u1 + carry
  let pLo := UInt64.ofNat (qEst.toNat * d.toNat)
  let pHi := UInt64.ofNat (qEst.toNat * d.toNat / 2 ^ 64)
  let b0 : UInt64 := if u0.toNat < pLo.toNat then 1 else 0
  let rLo0 := u0 - pLo
  let rHi0 := u1 - pHi - b0
  let ge1 := rHi0 != 0 || decide (d.toNat ≤ rLo0.toNat)
  let sub1 := if ge1 then d else 0
  let b1 : UInt64 := if rLo0.toNat < sub1.toNat then 1 else 0
  let rLo1 := rLo0 - sub1
  let rHi1 := rHi0 - b1
  let ge2 := rHi1 != 0 || decide (d.toNat ≤ rLo1.toNat)
  let sub2 := if ge2 then d else 0
  let rLo2 := rLo1 - sub2
  rLo2 >>> (s &&& 63)

/-- Helper: 128-bit unsigned subtraction `(aHi * 2^64 + aLo) - (bHi * 2^64 + bLo) mod 2^128`
computed limb-by-limb in 64-bit words. -/
theorem sub128_limbs (aHi aLo bHi bLo : UInt64) :
    let borrow : UInt64 := if aLo.toNat < bLo.toNat then 1 else 0
    let rLo := aLo - bLo
    let rHi := aHi - bHi - borrow
    rHi.toNat * 2 ^ 64 + rLo.toNat =
      (aHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 - (bHi.toNat * 2 ^ 64 + bLo.toNat)) % 2 ^ 128 := by
  dsimp only
  have haH := aHi.toNat_lt; have haL := aLo.toNat_lt
  have hbH := bHi.toNat_lt; have hbL := bLo.toNat_lt
  have hModSub : ∀ x y : ℕ, x < 2 ^ 64 → y < 2 ^ 64 →
      (UInt64.ofNat x - UInt64.ofNat y).toNat = if x < y then x + 2 ^ 64 - y else x - y := fun x y hx hy => by
    rw [UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    split_ifs with hlt
    · have : 2 ^ 64 - y + x = x + 2 ^ 64 - y := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have : 2 ^ 64 - y + x = (x - y) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hrLo : (aLo - bLo).toNat = if aLo.toNat < bLo.toNat then aLo.toNat + 2 ^ 64 - bLo.toNat else aLo.toNat - bLo.toNat := by
    have := hModSub aLo.toNat bLo.toNat haL hbL
    rwa [UInt64.ofNat_toNat, UInt64.ofNat_toNat] at this
  have hDiffHi : (aHi - bHi).toNat = if aHi.toNat < bHi.toNat then aHi.toNat + 2 ^ 64 - bHi.toNat else aHi.toNat - bHi.toNat := by
    have := hModSub aHi.toNat bHi.toNat haH hbH
    rwa [UInt64.ofNat_toNat, UInt64.ofNat_toNat] at this
  split_ifs with hL
  · rw [hrLo, ite_eq_left hL]
    have hb1 : ((1 : UInt64)).toNat = 1 := rfl
    have hrHi : (aHi - bHi - 1).toNat =
        if (aHi - bHi).toNat < 1 then (aHi - bHi).toNat + 2 ^ 64 - 1 else (aHi - bHi).toNat - 1 := by
      have := hModSub (aHi - bHi).toNat 1 (UInt64.toNat_lt _) (by decide)
      rwa [UInt64.ofNat_toNat] at this
    rw [hrHi, hDiffHi]
    by_cases hH : aHi.toNat < bHi.toNat
    · rw [ite_eq_left hH, ite_eq_right (by omega)]
      have h1 : aHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 - (bHi.toNat * 2 ^ 64 + bLo.toNat) =
          (aHi.toNat + 2 ^ 64 - bHi.toNat - 1) * 2 ^ 64 + (aLo.toNat + 2 ^ 64 - bLo.toNat) := by
        zify [show bHi.toNat ≤ aHi.toNat + 2 ^ 64 by omega,
              show 1 ≤ aHi.toNat + 2 ^ 64 - bHi.toNat by omega,
              show bLo.toNat ≤ aLo.toNat + 2 ^ 64 by omega,
              show bHi.toNat * 2 ^ 64 + bLo.toNat ≤ aHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 by nlinarith]
        ring
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right hH]
      by_cases hEq : aHi.toNat = bHi.toNat
      · rw [ite_eq_left (by omega)]
        have h1 : aHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 - (bHi.toNat * 2 ^ 64 + bLo.toNat) =
            (2 ^ 64 - 1) * 2 ^ 64 + (aLo.toNat + 2 ^ 64 - bLo.toNat) := by
          rw [hEq]
          zify [show bLo.toNat ≤ aLo.toNat + 2 ^ 64 by omega,
                show bHi.toNat * 2 ^ 64 + bLo.toNat ≤ bHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 by omega]
          ring
        rw [h1, Nat.mod_eq_of_lt (by omega)]; simp [hEq]
      · rw [ite_eq_right (by omega)]
        have h1 : aHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 - (bHi.toNat * 2 ^ 64 + bLo.toNat) =
            ((aHi.toNat - bHi.toNat - 1) * 2 ^ 64 + (aLo.toNat + 2 ^ 64 - bLo.toNat)) + 2 ^ 128 := by
          zify [show bHi.toNat ≤ aHi.toNat by omega,
                show 1 ≤ aHi.toNat - bHi.toNat by omega,
                show bLo.toNat ≤ aLo.toNat + 2 ^ 64 by omega,
                show bHi.toNat * 2 ^ 64 + bLo.toNat ≤ aHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 by omega]
          ring
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [hrLo, ite_eq_right hL, UInt64.sub_zero, hDiffHi]
    by_cases hH : aHi.toNat < bHi.toNat
    · rw [ite_eq_left hH]
      have h1 : aHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 - (bHi.toNat * 2 ^ 64 + bLo.toNat) =
          (aHi.toNat + 2 ^ 64 - bHi.toNat) * 2 ^ 64 + (aLo.toNat - bLo.toNat) := by
        zify [show bHi.toNat ≤ aHi.toNat + 2 ^ 64 by omega,
              show bLo.toNat ≤ aLo.toNat by omega,
              show bHi.toNat * 2 ^ 64 + bLo.toNat ≤ aHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 by omega]
        ring
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right hH]
      have h1 : aHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 - (bHi.toNat * 2 ^ 64 + bLo.toNat) =
          ((aHi.toNat - bHi.toNat) * 2 ^ 64 + (aLo.toNat - bLo.toNat)) + 2 ^ 128 := by
        zify [show bHi.toNat ≤ aHi.toNat by omega,
              show bLo.toNat ≤ aLo.toNat by omega,
              show bHi.toNat * 2 ^ 64 + bLo.toNat ≤ aHi.toNat * 2 ^ 64 + aLo.toNat + 2 ^ 128 by omega]
        ring
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **Master limb-by-limb identity:** `remU128NormLimb` on normalized `(u1, u0)` equals
`remU128Norm` bit-for-bit on ALL arbitrary `UInt64` inputs! -/
theorem remU128Norm_limb_eq (uHi uLo pow2s s d v : UInt64) :
    let loProd := uLo.toNat * pow2s.toNat
    let u0 := UInt64.ofNat loProd
    let u1 := uHi * pow2s + UInt64.ofNat (loProd / 2 ^ 64)
    remU128NormLimb u1 u0 s d v = remU128Norm uHi uLo pow2s s d v := by
  intro loProd u0 u1
  unfold remU128NormLimb remU128Norm
  dsimp only
  -- Step 1: `qEst` agreement
  have hqLo : (UInt64.ofNat (u1.toNat * v.toNat)).toNat = (u1.toNat * v.toNat) % 2 ^ 64 :=
    UInt64.toNat_ofNat'
  have hqHiLt : u1.toNat * v.toNat / 2 ^ 64 < 2 ^ 64 := by
    have := u1.toNat_lt; have := v.toNat_lt
    exact Nat.div_lt_of_lt_mul (by nlinarith)
  have hqHi : (UInt64.ofNat (u1.toNat * v.toNat / 2 ^ 64)).toNat = u1.toNat * v.toNat / 2 ^ 64 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hqHiLt]
  have hCarry : (if (UInt64.ofNat (u1.toNat * v.toNat) + u0).toNat <
      (UInt64.ofNat (u1.toNat * v.toNat)).toNat then (1 : UInt64) else 0).toNat =
      ((u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat) / 2 ^ 64 := by
    rw [UInt64.toNat_add, hqLo]
    have h1 : (u1.toNat * v.toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
    have h2 : u0.toNat < 2 ^ 64 := u0.toNat_lt
    split_ifs with hlt
    · have hge : 2 ^ 64 ≤ (u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat := by
        by_contra hlt'; push Not at hlt'
        rw [Nat.mod_eq_of_lt hlt'] at hlt; omega
      have h1 : (u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat =
          ((u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat - 2 ^ 64) + 2 ^ 64 := by omega
      have hlt64 : (u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat - 2 ^ 64 < 2 ^ 64 := by omega
      have h2 : ((u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat) / 2 ^ 64 = 1 := by
        rw [h1, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt64, Nat.zero_add]
      rw [h2]; rfl
    · have hlt' : (u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat < 2 ^ 64 := by
        by_contra hge; push Not at hge
        have hmod : ((u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat) % 2 ^ 64 =
            (u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat - 2 ^ 64 := by
          have hsplit : (u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat =
              ((u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat - 2 ^ 64) + 2 ^ 64 := by omega
          conv_lhs => rw [hsplit]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hlt; omega
      have : ((u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat) / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlt'
      rw [this]; rfl
  have hDivSplit : (u1.toNat * v.toNat + u0.toNat) / 2 ^ 64 =
      u1.toNat * v.toNat / 2 ^ 64 + ((u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat) / 2 ^ 64 := by
    have h1 : u1.toNat * v.toNat + u0.toNat =
        2 ^ 64 * (u1.toNat * v.toNat / 2 ^ 64) + ((u1.toNat * v.toNat) % 2 ^ 64 + u0.toNat) := by
      linarith [Nat.div_add_mod (u1.toNat * v.toNat) (2 ^ 64)]
    rw [h1, Nat.mul_add_div (by positivity : 0 < 2 ^ 64)]
  have hQEst : UInt64.ofNat (u1.toNat * v.toNat / 2 ^ 64) + u1 +
      (if (UInt64.ofNat (u1.toNat * v.toNat) + u0).toNat <
        (UInt64.ofNat (u1.toNat * v.toNat)).toNat then (1 : UInt64) else 0) =
      UInt64.ofNat ((u1.toNat * v.toNat + u0.toNat) / 2 ^ 64) + u1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add (UInt64.ofNat (u1.toNat * v.toNat / 2 ^ 64) + u1),
      UInt64.toNat_add (UInt64.ofNat (u1.toNat * v.toNat / 2 ^ 64)) u1,
      UInt64.toNat_add (UInt64.ofNat ((u1.toNat * v.toNat + u0.toNat) / 2 ^ 64)) u1,
      hqHi, hCarry, UInt64.toNat_ofNat' (n := (u1.toNat * v.toNat + u0.toNat) / 2 ^ 64), hDivSplit]
    conv_lhs => rw [Nat.mod_add_mod]
    conv_rhs => rw [Nat.mod_add_mod]
    congr 1; omega
  rw [hQEst]
  set qEst := UInt64.ofNat ((u1.toNat * v.toNat + u0.toNat) / 2 ^ 64) + u1
  -- Step 2: `r0 = rHi0 * 2^64 + rLo0`
  have hpLo : (UInt64.ofNat (qEst.toNat * d.toNat)).toNat = (qEst.toNat * d.toNat) % 2 ^ 64 := UInt64.toNat_ofNat'
  have hpHiLt : qEst.toNat * d.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by have := qEst.toNat_lt; have := d.toNat_lt; nlinarith)
  have hpHi : (UInt64.ofNat (qEst.toNat * d.toNat / 2 ^ 64)).toNat = qEst.toNat * d.toNat / 2 ^ 64 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpHiLt]
  have hpRecomb : (UInt64.ofNat (qEst.toNat * d.toNat / 2 ^ 64)).toNat * 2 ^ 64 +
      (UInt64.ofNat (qEst.toNat * d.toNat)).toNat = qEst.toNat * d.toNat := by
    rw [hpHi, hpLo, mul_comm _ (2 ^ 64), Nat.div_add_mod]
  have hqdLt : qEst.toNat * d.toNat < 2 ^ 128 := by
    have := qEst.toNat_lt; have := d.toNat_lt; nlinarith
  set pLo := UInt64.ofNat (qEst.toNat * d.toNat)
  set pHi := UInt64.ofNat (qEst.toNat * d.toNat / 2 ^ 64)
  set rLo0 := u0 - pLo
  set rHi0 := u1 - pHi - (if u0.toNat < pLo.toNat then 1 else 0)
  set r0 := (u1.toNat * 2 ^ 64 + u0.toNat + 2 ^ 128 - qEst.toNat * d.toNat % 2 ^ 128) % 2 ^ 128
  have hr0Eq : rHi0.toNat * 2 ^ 64 + rLo0.toNat = r0 := by
    have h := sub128_limbs u1 u0 pHi pLo
    dsimp only at h
    rw [hpRecomb] at h
    dsimp only [r0, rHi0, rLo0]
    rw [Nat.mod_eq_of_lt hqdLt]
    exact h
  -- Helper for conditional single-word subtraction from a 128-bit pair `(h, l)`
  have hCondSub : ∀ (h l : UInt64),
      let r := h.toNat * 2 ^ 64 + l.toNat
      let ge := (h != 0) || decide (d.toNat ≤ l.toNat)
      let sub := if ge then d else 0
      let b : UInt64 := if l.toNat < sub.toNat then 1 else 0
      (h - b).toNat * 2 ^ 64 + (l - sub).toNat = if d.toNat ≤ r then r - d.toNat else r := fun h l => by
    dsimp only
    have hge_iff : ((h != 0) || decide (d.toNat ≤ l.toNat)) = decide (d.toNat ≤ h.toNat * 2 ^ 64 + l.toNat) := by
      have hdLt := d.toNat_lt
      by_cases hh : h = 0
      · subst hh; simp
      · have hpos : 0 < h.toNat := Nat.pos_of_ne_zero (fun hz => hh (UInt64.toNat_inj.mp hz))
        have hne : (h != 0) = true := bne_iff_ne.mpr hh
        rw [hne, Bool.true_or, decide_eq_true (by nlinarith)]
    rw [hge_iff]
    by_cases hle : d.toNat ≤ h.toNat * 2 ^ 64 + l.toNat
    · rw [decide_eq_true hle, ite_eq_left rfl, ite_eq_left hle]
      have hs := sub128_limbs h l 0 d
      dsimp only at hs
      rw [UInt64.sub_zero] at hs
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0, Nat.zero_mul, Nat.zero_add] at hs
      have hlt128 : h.toNat * 2 ^ 64 + l.toNat - d.toNat < 2 ^ 128 := by
        have := h.toNat_lt; have := l.toNat_lt; omega
      have hadd : h.toNat * 2 ^ 64 + l.toNat + 2 ^ 128 - d.toNat =
          (h.toNat * 2 ^ 64 + l.toNat - d.toNat) + 2 ^ 128 := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt128] at hs
      exact hs
    · rw [decide_eq_false hle, ite_eq_right (by decide : false ≠ true), ite_eq_right hle]
      have h0 : ¬ (l.toNat < (0 : UInt64).toNat) := by simp
      rw [ite_eq_right h0, UInt64.sub_zero, UInt64.sub_zero]
  -- Step 3: Apply `hCondSub` twice!
  have hStep1 := hCondSub rHi0 rLo0
  dsimp only at hStep1
  rw [hr0Eq] at hStep1
  set ge1 := (rHi0 != 0) || decide (d.toNat ≤ rLo0.toNat)
  set sub1 := if ge1 then d else 0
  set rLo1 := rLo0 - sub1
  set rHi1 := rHi0 - (if rLo0.toNat < sub1.toNat then 1 else 0)
  have hStep2 := hCondSub rHi1 rLo1
  dsimp only at hStep2
  rw [hStep1] at hStep2
  set r1 := if d.toNat ≤ r0 then r0 - d.toNat else r0
  set r2 := if d.toNat ≤ r1 then r1 - d.toNat else r1
  set ge2 := (rHi1 != 0) || decide (d.toNat ≤ rLo1.toNat)
  set sub2 := if ge2 then d else 0
  have hrLo2Eq : rLo1 - sub2 = UInt64.ofNat r2 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', ← hStep2, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  rw [hrLo2Eq]

end PtxSym

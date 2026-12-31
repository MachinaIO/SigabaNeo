import SigabaNeoStd.Lattices.GPU.Trapdoor.Mass
import SigabaNeoStd.Lattices.Trapdoor.MP12.RowProfile

/-!
# Bucket sizes of the scalar samplers in the CUDA profile

The definitions follow `cuda/mp12.cuh`: `digit_half`, `lift_half`, `G/2`
and `S/2`. Each one is a valid geometric scale for the corresponding exact
Gaussian width.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Geometric

open SigabaNeo.Lattices.Trapdoor.MP12

/-- `g_log` in `mp12.cuh`. -/
def gLog (b : ℕ) : ℕ := Nat.clog 2 (min b 2013265921) + 3

theorem log_le (b : ℕ) : Nat.clog 2 (min b 2013265921) ≤ 31 :=
  Nat.clog_le_of_le_pow ((min_le_right _ _).trans (by decide))

theorem gLog_le (b : ℕ) : gLog b ≤ 34 := Nat.add_le_add_right (log_le b) 3

theorem G_le (b : ℕ) : Profile.G b ≤ 2^34 :=
  pow_le_pow_right₀ (by norm_num) (gLog_le b)

/-- `digit_half` in `mp12.cuh`: 4 for a power of two and 8 otherwise. -/
def digitHalf (b : ℕ) : ℕ := if b = 2 ^ Nat.clog 2 b then 4 else 8

/-- `norm_at` in `mp12.cuh`. -/
def normAt (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => normAt b i * b * b + 1

/-- The loop of `lift_half`, with the remaining iterations, the index and the bucket. -/
def liftGo (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, h => h
  | fuel+1, j, h =>
    if 2013265921 * 2013265921 < N * 4^j then h else liftGo N fuel (j+1) (h/2)

/-- `lift_half` in `mp12.cuh`, where n is K-1. -/
def liftHalf (b n : ℕ) : ℕ := liftGo (normAt b n) 32 0 (2 ^ gLog b)

/-- `G/2` in `mp12.cuh`. -/
def gadgetHalf (b : ℕ) : ℕ := 2 ^ gLog b / 2

/-- `S/2` in `mp12.cuh`. -/
def whiteHalf (b : ℕ) : ℕ := 2 ^ gLog b * 2^18 / 2

theorem gadgetHalf_eq (b : ℕ) :
    gadgetHalf b = 2 ^ (Nat.clog 2 (min b 2013265921) + 2) := by
  have e : 2 ^ (Nat.clog 2 (min b 2013265921) + 3) =
      2 ^ (Nat.clog 2 (min b 2013265921) + 2) * 2 := by ring
  unfold gadgetHalf gLog
  omega

theorem whiteHalf_eq (b : ℕ) : whiteHalf b = gadgetHalf b * 2^18 := by
  have e : 2 ^ (Nat.clog 2 (min b 2013265921) + 3) =
      2 ^ (Nat.clog 2 (min b 2013265921) + 2) * 2 := by ring
  rw [gadgetHalf_eq]
  unfold whiteHalf gLog
  omega

theorem gadget_eq (b : ℕ) : Profile.G b = 2 * (gadgetHalf b : ℝ) := by
  rw [gadgetHalf_eq, Profile.G]
  push_cast
  ring

theorem white_eq (b : ℕ) : Profile.S b = 2 * (whiteHalf b : ℝ) := by
  rw [whiteHalf_eq, Profile.S, gadget_eq]
  push_cast
  ring

theorem four_le_gadgetHalf (b : ℕ) : (4 : ℝ) ≤ gadgetHalf b := by
  have h : (1:ℝ) ≤ 2 ^ Nat.clog 2 (min b 2013265921) := one_le_pow₀ (by norm_num)
  rw [gadgetHalf_eq]
  push_cast
  rw [pow_add]
  linarith

theorem gadget_scale {b : ℕ} (_hb : 2 ≤ b) : Scale (Profile.G b) (gadgetHalf b) := by
  have h := four_le_gadgetHalf b
  have e := gadget_eq b
  exact ⟨by linarith, by linarith, e.le⟩

theorem white_scale {b : ℕ} (_hb : 2 ≤ b) : Scale (Profile.S b) (whiteHalf b) := by
  have h := four_le_gadgetHalf b
  have e := white_eq b
  have w : (whiteHalf b : ℝ) = gadgetHalf b * 2^18 := by
    rw [whiteHalf_eq]
    push_cast
    ring
  exact ⟨by linarith, by linarith, e.le⟩

private theorem le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : 0 < x + y)]

theorem digit_scale {b n : ℕ} (pr : Radix 2013265921 b n (Profile.G b) 0) (i : ℕ)
    (hi : i < n) : Scale (Digits.width b (Profile.G b) i) (digitHalf b) := by
  have hb := pr.base
  have hq : b < 2013265921 := lt_of_le_of_lt
    (by simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n by omega)) pr.minimal
  have hT := Nat.le_pow_clog (by decide : 1 < 2) b
  have hU : 2 ^ Nat.clog 2 b < 2 * b := by
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < b by omega)
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.clog_pos (by decide : 1 < 2) hb).ne'
    rw [ha] at hp ⊢
    rw [Nat.pred_succ] at hp
    rw [pow_succ]
    omega
  have hG : Profile.G b = 8 * ((2 ^ Nat.clog 2 b : ℕ) : ℝ) := by
    rw [Profile.G, min_eq_left hq.le, pow_add]
    push_cast
    ring
  generalize Profile.G b = g at hG ⊢
  have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hN := Digits.one_le_norm b i
  have hM : (0:ℝ) < 1 + (b:ℝ)^2 * Digits.norm b i := by positivity
  have hw0 : 0 ≤ Digits.width b g i := by
    rw [Digits.width, hG]
    positivity
  have hw := Digits.width_sq b g i
  rw [Digits.norm_succ, ← mul_div_assoc] at hw
  have hbN : 4 ≤ (b:ℝ)^2 * Digits.norm b i := by nlinarith
  unfold digitHalf
  split_ifs with hp
  · have hg : g = 8 * (b:ℝ) := by rw [hG, ← hp]
    have lo : (7:ℝ) ≤ Digits.width b g i := by
      apply le_of_sq hw0
      rw [hw, le_div_iff₀ hM, hg]
      nlinarith
    have up : Digits.width b g i ≤ 8 := by
      apply le_of_sq (by norm_num)
      rw [hw, div_le_iff₀ hM, hg]
      nlinarith
    exact ⟨lo, by push_cast; linarith, by push_cast; linarith⟩
  · have hT1 : (b:ℝ) + 1 ≤ ((2 ^ Nat.clog 2 b : ℕ) : ℝ) := by
      exact_mod_cast (show b + 1 ≤ 2 ^ Nat.clog 2 b by omega)
    have hT2 : ((2 ^ Nat.clog 2 b : ℕ) : ℝ) ≤ 2 * b := by exact_mod_cast hU.le
    generalize ((2 ^ Nat.clog 2 b : ℕ) : ℝ) = t at hG hT1 hT2
    have h1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hT1 2) (by linarith : 0 ≤ Digits.norm b i)
    have h2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) hT2 2) (by linarith : 0 ≤ Digits.norm b i)
    have h3 : 1 ≤ (2 * (b:ℝ) + 1) * Digits.norm b i := by nlinarith
    have lo : (8:ℝ) ≤ Digits.width b g i := by
      apply le_of_sq hw0
      rw [hw, le_div_iff₀ hM, hG]
      nlinarith
    have up : Digits.width b g i ≤ 16 := by
      apply le_of_sq (by norm_num)
      rw [hw, div_le_iff₀ hM, hG]
      nlinarith
    exact ⟨by linarith, by push_cast; linarith, by push_cast; linarith⟩

theorem normAt_eq (b : ℕ) : ∀ i, (normAt b i : ℝ) = Digits.norm b i
  | 0 => by simp [normAt, Digits.norm]
  | i+1 => by
    rw [normAt, Digits.norm_succ, ← normAt_eq b i]
    push_cast
    ring

theorem normAt_pos (b i : ℕ) : 1 ≤ normAt b i := by
  cases i <;> simp [normAt]

theorem norm_le_twice {b : ℕ} (hb : 2 ≤ b) :
    ∀ i, Digits.norm b i ≤ 2 * ((b:ℝ)^i)^2
  | 0 => by simp [Digits.norm]
  | i+1 => by
    have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb
    have ih := norm_le_twice hb i
    have hp : 0 ≤ ((b:ℝ)^i)^2 := by positivity
    have hb2 : (4:ℝ) ≤ (b:ℝ)^2 := by nlinarith
    rw [Digits.norm, show (b:ℝ)^(i+1) = (b:ℝ)^i * b from pow_succ _ _, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hb2 hp]

theorem normAt_lt {b i : ℕ} (hb : 2 ≤ b) (hi : b^i < 2013265921) :
    normAt b i < 2^63 := by
  have ht : normAt b i ≤ 2 * (b^i)^2 := by
    have h := norm_le_twice hb i
    rw [← normAt_eq] at h
    exact_mod_cast h
  exact ht.trans_lt ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hi.le 2)).trans_lt (by decide))

/-- The loop stops at the first index whose shifted norm exceeds the squared modulus. -/
theorem liftGo_spec (N : ℕ) : ∀ fuel j h, 2013265921 * 2013265921 < N * 4^(j+fuel) →
    ∃ k, liftGo N fuel j h = h / 2^k ∧ 2013265921 * 2013265921 < N * 4^(j+k) ∧
      ∀ i, j ≤ i → i < j+k → N * 4^i ≤ 2013265921 * 2013265921
  | 0, j, h, hf => ⟨0, by rw [liftGo, pow_zero, Nat.div_one], hf, by intro i h1 h2; omega⟩
  | fuel+1, j, h, hf => by
    by_cases hc : 2013265921 * 2013265921 < N * 4^j
    · exact ⟨0, by rw [liftGo, ite_eq_left hc, pow_zero, Nat.div_one], hc,
        by intro i h1 h2; omega⟩
    · obtain ⟨k, e, h1, h2⟩ := liftGo_spec N fuel (j+1) (h/2)
        (by rwa [show j+1+fuel = j+(fuel+1) by omega])
      refine ⟨k+1, ?_, by rwa [show j+(k+1) = j+1+k by omega], ?_⟩
      · rw [liftGo, ite_eq_right hc, e, Nat.div_div_eq_div_mul, pow_succ']
      · intro i hi hk
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact not_lt.mp hc
        · exact h2 i hlt (by omega)

/-- The lift bucket is a power of two and a valid scale. -/
theorem lift_spec {b n : ℕ} (pr : Radix 2013265921 b n (Profile.G b) 0) :
    ∃ m, liftHalf b n = 2^m ∧
      Scale (Radix.liftWidth 2013265921 b n (Profile.G b)) (2^m) := by
  obtain ⟨k, e, h1, h2⟩ := liftGo_spec (normAt b n) 32 0 (2 ^ gLog b)
    (lt_of_lt_of_le (by norm_num : 2013265921 * 2013265921 < 1 * 4^(0+32))
      (Nat.mul_le_mul_right _ (normAt_pos b n)))
  rw [Nat.zero_add] at h1
  have hbr : (2:ℝ) ≤ b := by exact_mod_cast pr.base
  have hN := Digits.one_le_norm b n
  have hr0 := Real.sqrt_nonneg (Digits.norm b n)
  have hr2 := Real.sq_sqrt (by linarith : 0 ≤ Digits.norm b n)
  have hP : (0:ℝ) < 2^k := by positivity
  have h4 : (4:ℝ)^k = (2^k)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have lo : (2013265921:ℝ) ≤ 2^k * Real.sqrt (Digits.norm b n) := by
    apply le_of_sq (by positivity)
    have c : ((2013265921 * 2013265921 : ℕ) : ℝ) < ((normAt b n * 4^k : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at c
    rw [normAt_eq] at c
    rw [mul_pow, hr2, ← h4]
    linarith
  have up : 2^k * Real.sqrt (Digits.norm b n) ≤ 2 * 2013265921 := by
    apply le_of_sq (by norm_num)
    rw [mul_pow, hr2, ← h4]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hm : ((b:ℝ)^n) < 2013265921 := by exact_mod_cast pr.minimal
      have hn := norm_le_twice pr.base n
      have hp : (0:ℝ) ≤ (b:ℝ)^n := by positivity
      rw [pow_zero]
      nlinarith
    · have c : ((normAt b n * 4^(k-1) : ℕ) : ℝ) ≤ ((2013265921 * 2013265921 : ℕ) : ℝ) := by
        exact_mod_cast h2 (k-1) (Nat.zero_le _) (by omega)
      push_cast at c
      rw [normAt_eq] at c
      have e4 : (4:ℝ)^k = 4^(k-1) * 4 := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [e4]
      linarith
  have hs : (7:ℝ) ≤ Radix.liftWidth 2013265921 b n (Profile.G b) :=
    (floorWidth_ge 0).trans pr.lift_width
  have hG : Profile.G b = ((2 ^ gLog b : ℕ) : ℝ) := by
    rw [Profile.G, gLog]
    push_cast
    rfl
  unfold Radix.liftWidth at hs ⊢
  rw [hG] at hs ⊢
  rw [le_div_iff₀ (by norm_num)] at hs
  have hlt : 2^k < 2 ^ gLog b := by
    have hg : (0:ℝ) ≤ ((2 ^ gLog b : ℕ) : ℝ) := Nat.cast_nonneg _
    have c : ((2^k : ℕ) : ℝ) < ((2 ^ gLog b : ℕ) : ℝ) := by
      push_cast at hs hg ⊢
      nlinarith [mul_le_mul_of_nonneg_left up hg]
    exact_mod_cast c
  have hk : k ≤ gLog b := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt).le
  refine ⟨gLog b - k, ?_, ?_⟩
  · rw [liftHalf, e, Nat.pow_div hk (by decide)]
  · have eg : ((2 ^ gLog b : ℕ) : ℝ) = 2^(gLog b - k) * 2^k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
      push_cast
      rfl
    have hH : (0:ℝ) < 2^(gLog b - k) := by positivity
    rw [eg] at hs ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by norm_num)]
      exact hs
    · push_cast
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left lo hH.le]
    · push_cast
      rw [div_le_iff₀ (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left up hH.le]

theorem liftHalf_pow {b n : ℕ} (pr : Radix 2013265921 b n (Profile.G b) 0) :
    ∃ m, liftHalf b n = 2^m :=
  let ⟨m, e, _⟩ := lift_spec pr
  ⟨m, e⟩

theorem lift_scale {b n : ℕ} (pr : Radix 2013265921 b n (Profile.G b) 0) :
    Scale (Radix.liftWidth 2013265921 b n (Profile.G b)) (liftHalf b n) := by
  obtain ⟨m, e, h⟩ := lift_spec pr
  rw [e]
  exact h

end SigabaNeo.Lattices.GPU.Trapdoor.Geometric

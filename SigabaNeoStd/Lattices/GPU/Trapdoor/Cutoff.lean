import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The dyadic rejection cutoff of the CUDA trapdoor sampler

`cutoff` mirrors the natural-number arithmetic of `sigaba::mp12::cutoff` in
`cuda/fixed.cuh`. The input `r` is `⌊2^224 u⌋` as an unsigned Q32.224 word and `piWord` is
the Q32.224 constant that rounds `π` up. The routine returns a 192-bit lower cutoff for
`min 1 (2^bucket * exp (-π u))`.

`cutoff_bound` states that the cutoff never exceeds the real target and misses it by at
most `2^-190`, for every bucket below sixteen.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

/-- One fixed-point squaring at scale `N`, rounded down. -/
def squareFloor (N b : ℕ) : ℕ := b * b / N

/-- The CUDA cutoff. It is zero when `r ≥ 64 * 2^224`. Otherwise it starts from
`2^448 - a` with `a = ⌊piWord (r + 1) / 2^224⌋ + 1`, squares 224 times at scale `2^448`
and returns `min (2^192 - 1) ⌊b 2^bucket / 2^256⌋`. -/
def cutoff (piWord r bucket : ℕ) : ℕ :=
  if 64 * 2 ^ 224 ≤ r then 0
  else
    min (2 ^ 192 - 1)
      ((squareFloor (2 ^ 448))^[224] (2 ^ 448 - (piWord * (r + 1) / 2 ^ 224 + 1)) *
        2 ^ bucket / 2 ^ 256)

/-- Real bounds for a natural-number floor division whose divisor casts to `D`. -/
private theorem cast_div_bounds (m : ℕ) {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : (n : ℝ) = D) :
    ((m / n : ℕ) : ℝ) * D ≤ (m : ℝ) ∧ (m : ℝ) < (((m / n : ℕ) : ℝ) + 1) * D := by
  subst hD
  constructor
  · exact_mod_cast Nat.div_mul_le_self m n
  · have h : m < (m / n + 1) * n := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ m hn
    exact_mod_cast h

/-- Iterated floored squaring tracks the exact power from below. The gap after `k` steps
is at most `(2^k - 1) / N`, since squaring is 2-Lipschitz on the unit interval. -/
private theorem iterate_squareFloor_bounds {N : ℕ} (hN : 0 < N) {b : ℕ} (hb : b ≤ N)
    (k : ℕ) :
    (((squareFloor N)^[k] b : ℕ) : ℝ) / N ≤ ((b : ℝ) / N) ^ 2 ^ k ∧
      ((b : ℝ) / N) ^ 2 ^ k ≤ (((squareFloor N)^[k] b : ℕ) : ℝ) / N + (2 ^ k - 1) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc0 : 0 ≤ (b : ℝ) / N := by positivity
  have hc1 : (b : ℝ) / N ≤ 1 := by
    rw [div_le_one hN']
    exact_mod_cast hb
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Function.iterate_succ_apply']
    generalize (squareFloor N)^[k] b = B at ih1 ih2 ⊢
    have hcsq : ((b : ℝ) / N) ^ 2 ^ (k + 1) = (((b : ℝ) / N) ^ 2 ^ k) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hcsq]
    have hcle : ((b : ℝ) / N) ^ 2 ^ k ≤ 1 := pow_le_one₀ hc0 hc1
    generalize ((b : ℝ) / N) ^ 2 ^ k = c at ih1 ih2 hcle ⊢
    obtain ⟨d1, d2⟩ := cast_div_bounds (B * B) hN (D := (N : ℝ)) rfl
    have hT : squareFloor N B = B * B / N := rfl
    rw [hT]
    generalize (((B * B / N : ℕ) : ℝ)) = T at d1 d2 ⊢
    have hβ0 : 0 ≤ (B : ℝ) / N := by positivity
    have hq : ((B * B : ℕ) : ℝ) = ((B : ℝ) / N) ^ 2 * N * N := by
      push_cast
      field_simp
    rw [hq] at d1 d2
    have h3 : (c - (B : ℝ) / N) * N ≤ 2 ^ k - 1 := by
      have h := ih2
      rw [← sub_le_iff_le_add', le_div_iff₀ hN'] at h
      exact h
    generalize (B : ℝ) / N = β at ih1 hβ0 d1 d2 h3
    have d1' : T ≤ β ^ 2 * N := le_of_mul_le_mul_right d1 hN'
    have d2' : β ^ 2 * N < T + 1 := lt_of_mul_lt_mul_right d2 hN'.le
    have hsq : β ^ 2 ≤ c ^ 2 := by nlinarith
    constructor
    · rw [div_le_iff₀ hN']
      exact d1'.trans (mul_le_mul_of_nonneg_right hsq hN'.le)
    · have h4 : c ^ 2 - β ^ 2 ≤ 2 * (c - β) := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 hN'.le
      have h6 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [← add_div, le_div_iff₀ hN', h6]
      linarith

/-- The exact power `(1 - y/n)^n` lies below `exp (-y)` with relative gap at most `y²/n`. -/
private theorem one_sub_div_pow_bounds {n : ℕ} (hn : 0 < n) {y : ℝ} (hy0 : 0 ≤ y)
    (hyn : y ≤ n) :
    (1 - y / n) ^ n ≤ Real.exp (-y) ∧
      Real.exp (-y) * (1 - y ^ 2 / n) ≤ (1 - y / n) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 ≤ y / n := by positivity
  have ht1 : y / n ≤ 1 := by
    rw [div_le_one hn']
    exact hyn
  have hexp : Real.exp (-y) = Real.exp (-(y / n)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have he : (n : ℝ) * -(y / n) ^ 2 = -(y ^ 2 / n) := by
    field_simp
  rw [hexp]
  generalize y / n = t at ht0 ht1 he ⊢
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hpos := Real.exp_pos (-t)
  have h2 : Real.exp (-t) * (1 + t) ≤ 1 := by
    have h := Real.add_one_le_exp t
    have hm : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith
  constructor
  · exact pow_le_pow_left₀ (by linarith) h1 n
  · have h3 : Real.exp (-t) * (1 - t ^ 2) ≤ 1 - t := by
      have h : Real.exp (-t) * (1 - t ^ 2) = Real.exp (-t) * (1 + t) * (1 - t) := by ring
      rw [h]
      nlinarith
    have h4 : 1 - y ^ 2 / n ≤ (1 - t ^ 2) ^ n := by
      have h := one_add_mul_le_pow (a := -t ^ 2) (by nlinarith) n
      rw [he] at h
      have e : (1 : ℝ) + -t ^ 2 = 1 - t ^ 2 := by ring
      rw [e] at h
      linarith
    have h5 : 0 ≤ 1 - t ^ 2 := by nlinarith
    calc Real.exp (-t) ^ n * (1 - y ^ 2 / n)
        ≤ Real.exp (-t) ^ n * (1 - t ^ 2) ^ n :=
          mul_le_mul_of_nonneg_left h4 (pow_nonneg hpos.le n)
      _ = (Real.exp (-t) * (1 - t ^ 2)) ^ n := (mul_pow _ _ _).symm
      _ ≤ (1 - t) ^ n := pow_le_pow_left₀ (mul_nonneg hpos.le h5) h3 n

/-- Rounding `π` and `u` up moves the exponent by at most `70 ε`. -/
private theorem exponent_bounds {ε π p u v y : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hπ0 : 0 < π) (hπ4 : π ≤ 4) (hp : π ≤ p) (hp' : p ≤ π + ε) (hu0 : 0 ≤ u)
    (hv : u < v) (hv' : v ≤ u + ε) (hv64 : v ≤ 64) (hy : p * v < y)
    (hy' : y ≤ p * v + ε) :
    π * u < y ∧ y ≤ π * u + 70 * ε ∧ y ≤ 326 := by
  have hv0 : 0 < v := lt_of_le_of_lt hu0 hv
  have h1 : π * u < π * v := mul_lt_mul_of_pos_left hv hπ0
  have h2 : π * v ≤ p * v := mul_le_mul_of_nonneg_right hp hv0.le
  have h3 : p * v ≤ (π + ε) * v := mul_le_mul_of_nonneg_right hp' hv0.le
  have h4 : (π + ε) * v ≤ (π + ε) * (u + ε) := mul_le_mul_of_nonneg_left hv' (by linarith)
  have h5 : π * ε ≤ 4 * ε := mul_le_mul_of_nonneg_right hπ4 hε0.le
  have h6 : ε * u ≤ ε * 64 := mul_le_mul_of_nonneg_left (by linarith) hε0.le
  have h7 : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 hε0.le
  have h8 : π * u ≤ 4 * 64 := mul_le_mul hπ4 (by linarith) hu0 (by norm_num)
  have hA : y ≤ π * u + 70 * ε := by nlinarith
  exact ⟨by linarith, hA, by linarith⟩

/-- The real error budget: the computed fraction `β` misses `exp (-π u)` by at most
`106347 ε`, where `ε` bounds every rounding step. -/
private theorem fraction_bounds {ε π u y β P : ℝ} (hε0 : 0 < ε) (hπu : 0 ≤ π * u)
    (hy1 : π * u < y) (hy2 : y ≤ π * u + 70 * ε) (hy3 : y ≤ 326)
    (hP1 : β ≤ P) (hP2 : P ≤ β + ε)
    (hE1 : P ≤ Real.exp (-y)) (hE2 : Real.exp (-y) * (1 - y ^ 2 * ε) ≤ P) :
    β ≤ Real.exp (-(π * u)) ∧ Real.exp (-(π * u)) ≤ β + 106347 * ε := by
  have hy0 : 0 ≤ y := by linarith
  have hmono : Real.exp (-y) ≤ Real.exp (-(π * u)) := Real.exp_le_exp.mpr (by linarith)
  have hE1' : Real.exp (-(π * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hEy1 : Real.exp (-y) ≤ 1 := hmono.trans hE1'
  have hEy0 := Real.exp_pos (-y)
  have hsplit : Real.exp (-y) = Real.exp (-(π * u)) * Real.exp (-(y - π * u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hd : 1 - (y - π * u) ≤ Real.exp (-(y - π * u)) := by
    have := Real.add_one_le_exp (-(y - π * u))
    linarith
  have hE0 := Real.exp_pos (-(π * u))
  have hlow : Real.exp (-(π * u)) - 70 * ε ≤ Real.exp (-y) := by
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hd hE0.le
    have h2 : Real.exp (-(π * u)) * (y - π * u) ≤ 1 * (70 * ε) :=
      mul_le_mul hE1' (by linarith) (by linarith) (by norm_num)
    linarith
  have hy2' : y ^ 2 ≤ 326 ^ 2 := pow_le_pow_left₀ hy0 hy3 2
  have hq : Real.exp (-y) * (y ^ 2 * ε) ≤ 1 * (326 ^ 2 * ε) :=
    mul_le_mul hEy1 (mul_le_mul_of_nonneg_right hy2' hε0.le) (by positivity) (by norm_num)
  refine ⟨by linarith, ?_⟩
  have hexpand : Real.exp (-y) * (1 - y ^ 2 * ε) =
      Real.exp (-y) - Real.exp (-y) * (y ^ 2 * ε) := by ring
  rw [hexpand] at hE2
  norm_num at hq
  linarith

/-- For `u ≥ 64` the target is already below the `2^-190` tolerance. -/
private theorem far_bound {K u : ℝ} (hK : K ≤ 2 ^ 15) (hu : 64 ≤ u) :
    K * Real.exp (-Real.pi * u) ≤ 1 / 2 ^ 190 := by
  have h192 : Real.exp 192 = Real.exp 1 ^ 192 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he : (2.7 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  have hpow : (2 : ℝ) ^ 205 ≤ Real.exp 192 := by
    rw [h192]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 192)
  have hπu : (192 : ℝ) ≤ Real.pi * u := by
    have h := mul_le_mul Real.pi_gt_three.le hu (by norm_num) Real.pi_pos.le
    linarith
  have hE : Real.exp (-Real.pi * u) ≤ 1 / 2 ^ 205 := by
    have h1 : Real.exp (-Real.pi * u) ≤ Real.exp (-192) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-192) ≤ 1 / 2 ^ 205 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hpow
    exact h1.trans h2
  calc K * Real.exp (-Real.pi * u) ≤ 2 ^ 15 * (1 / 2 ^ 205) :=
        mul_le_mul hK hE (Real.exp_pos _).le (by positivity)
    _ = 1 / 2 ^ 190 := by norm_num

/-- The CUDA cutoff is a lower dyadic approximation of `min 1 (2^bucket * exp (-π u))`
with absolute error at most `2^-190`. Here `r = ⌊2^224 u⌋` and `piWord / 2^224` rounds
`π` up within one unit in the last place. -/
theorem cutoff_bound {piWord r bucket : ℕ} {u : ℝ}
    (hpi : Real.pi ≤ (piWord : ℝ) / 2 ^ 224 ∧ (piWord : ℝ) / 2 ^ 224 ≤ Real.pi + 1 / 2 ^ 224)
    (hb : bucket < 16)
    (hr : (r : ℝ) ≤ 2 ^ 224 * u ∧ 2 ^ 224 * u < (r : ℝ) + 1) :
    (cutoff piWord r bucket : ℝ) / 2 ^ 192 ≤ min 1 (2 ^ bucket * Real.exp (-Real.pi * u)) ∧
      min 1 (2 ^ bucket * Real.exp (-Real.pi * u)) ≤
        (cutoff piWord r bucket : ℝ) / 2 ^ 192 + 1 / 2 ^ 190 := by
  have hK1 : (1 : ℝ) ≤ 2 ^ bucket := one_le_pow₀ (by norm_num)
  have hK2 : (2 : ℝ) ^ bucket ≤ 2 ^ 15 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hE0 := Real.exp_pos (-Real.pi * u)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  -- Name the scale `M = 2^224` and keep only the facts the argument needs.
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ 224 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ (by norm_num)
  have hMnat : ((2 ^ 224 : ℕ) : ℝ) = M := by rw [hM]; norm_cast
  have hNnat : ((2 ^ 448 : ℕ) : ℝ) = M * M := by
    rw [hM, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
  have h256 : ((2 ^ 256 : ℕ) : ℝ) = 2 ^ 32 * M := by rw [hM]; norm_cast
  have h192 : (2 : ℝ) ^ 192 = M / 2 ^ 32 := by rw [hM]; norm_num
  have h190 : (1 : ℝ) / 2 ^ 190 = 2 ^ 34 / M := by rw [hM]; norm_num
  rw [← hM] at hpi hr
  obtain ⟨hpi1, hpi2⟩ := hpi
  obtain ⟨hr1, hr2⟩ := hr
  have hu0 : 0 ≤ u := by
    by_contra h
    have : M * u < 0 := mul_neg_of_pos_of_neg hM0 (not_le.mp h)
    linarith
  unfold cutoff
  split_ifs with hfar
  · have hfar' : (64 : ℝ) * M ≤ r := by
      rw [← hMnat]
      exact_mod_cast hfar
    have hu64 : 64 ≤ u := by
      by_contra h
      have : M * u < M * 64 := mul_lt_mul_of_pos_left (not_le.mp h) hM0
      linarith
    have hfarb := far_bound hK2 hu64
    simp only [Nat.cast_zero, zero_div, zero_add]
    exact ⟨le_min (by norm_num) (by positivity), (min_le_right _ _).trans hfarb⟩
  · have hnear : (r : ℝ) + 1 ≤ 64 * M := by
      rw [← hMnat]
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_le hfar)
    -- The initial subtrahend `a`.
    obtain ⟨q1, q2⟩ := cast_div_bounds (piWord * (r + 1)) (n := 2 ^ 224) (by positivity) hMnat
    have hε0 : 0 < 1 / M := by positivity
    have hε1 : 1 / M ≤ 1 := by rw [div_le_one hM0]; exact hM1
    have hprod : ((piWord * (r + 1) : ℕ) : ℝ) =
        (piWord : ℝ) / M * (((r : ℝ) + 1) / M) * M * M := by
      push_cast
      field_simp
    rw [hprod] at q1 q2
    have q1' := le_of_mul_le_mul_right q1 hM0
    have q2' := lt_of_mul_lt_mul_right q2 hM0.le
    have hv1 : u < ((r : ℝ) + 1) / M := by
      rw [lt_div_iff₀ hM0]
      linarith
    have hv2 : ((r : ℝ) + 1) / M ≤ u + 1 / M := by
      rw [div_le_iff₀ hM0]
      have : (u + 1 / M) * M = M * u + 1 := by field_simp
      linarith
    have hv3 : ((r : ℝ) + 1) / M ≤ 64 := by
      rw [div_le_iff₀ hM0]
      exact hnear
    generalize hq : piWord * (r + 1) / 2 ^ 224 = q at q1' q2' ⊢
    have hy : (((q + 1 : ℕ) : ℝ)) / M = ((q : ℝ) + 1) / M := by push_cast; rfl
    have hyA : (piWord : ℝ) / M * (((r : ℝ) + 1) / M) < ((q : ℝ) + 1) / M := by
      rw [lt_div_iff₀ hM0]
      exact q2'
    have hyB : ((q : ℝ) + 1) / M ≤ (piWord : ℝ) / M * (((r : ℝ) + 1) / M) + 1 / M := by
      rw [div_le_iff₀ hM0]
      have : ((piWord : ℝ) / M * (((r : ℝ) + 1) / M) + 1 / M) * M =
          (piWord : ℝ) / M * (((r : ℝ) + 1) / M) * M + 1 := by field_simp
      linarith
    obtain ⟨hy1, hy2, hy3⟩ := exponent_bounds hε0 hε1 Real.pi_pos Real.pi_le_four hpi1 hpi2
      hu0 hv1 hv2 hv3 hyA hyB
    rw [← hy] at hy1 hy2 hy3
    have hπu : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
    have hy0 : 0 ≤ ((q + 1 : ℕ) : ℝ) / M := by positivity
    have haM : ((q + 1 : ℕ) : ℝ) ≤ 326 * M := by
      rw [div_le_iff₀ hM0] at hy3
      exact hy3
    have haN : q + 1 ≤ 2 ^ 448 := by
      have h : ((q + 1 : ℕ) : ℝ) ≤ ((2 ^ 448 : ℕ) : ℝ) := by
        rw [hNnat]
        have h326 : (326 : ℝ) ≤ M := by rw [hM]; norm_num
        have := mul_le_mul_of_nonneg_right h326 hM0.le
        linarith
      exact_mod_cast h
    -- The squaring loop. No arithmetic tactic may see the power `^ 2 ^ 224`, so its
    -- side conditions come first and the power is generalized at once.
    have h326 : (326 : ℝ) ≤ M := by rw [hM]; norm_num
    have hyn : ((q + 1 : ℕ) : ℝ) / M ≤ ((2 ^ 224 : ℕ) : ℝ) := by
      rw [hMnat]
      linarith
    have hgap : ((2 : ℝ) ^ 224 - 1) / ((2 ^ 448 : ℕ) : ℝ) ≤ 1 / M := by
      rw [hNnat, ← hM, div_le_div_iff₀ (mul_pos hM0 hM0) hM0]
      nlinarith
    have hc0 : (((2 ^ 448 - (q + 1) : ℕ) : ℝ)) / ((2 ^ 448 : ℕ) : ℝ) =
        1 - ((q + 1 : ℕ) : ℝ) / M / M := by
      rw [Nat.cast_sub haN, hNnat]
      field_simp
    have e : (((q + 1 : ℕ) : ℝ) / M) ^ 2 * (1 / M) = (((q + 1 : ℕ) : ℝ) / M) ^ 2 / M := by
      ring
    obtain ⟨hs1, hs2⟩ :=
      iterate_squareFloor_bounds (N := 2 ^ 448) (by positivity) (Nat.sub_le _ (q + 1)) 224
    obtain ⟨he1, he2'⟩ := one_sub_div_pow_bounds (n := 2 ^ 224) (by positivity) hy0 hyn
    rw [hc0] at hs1 hs2
    rw [hMnat, ← e] at he2'
    rw [hMnat] at he1
    generalize (1 - ((q + 1 : ℕ) : ℝ) / M / M) ^ 2 ^ 224 = P at hs1 hs2 he1 he2'
    generalize ((squareFloor (2 ^ 448))^[224] (2 ^ 448 - (q + 1))) = B at hs1 hs2 ⊢
    obtain ⟨hβ1, hβ2⟩ := fraction_bounds hε0 hπu hy1 hy2 hy3 hs1 (by linarith) he1 he2'
    have hneg : -(Real.pi * u) = -Real.pi * u := by ring
    rw [hneg] at hβ1 hβ2
    generalize Real.exp (-Real.pi * u) = E at hβ1 hβ2 hE0 ⊢
    -- The final shift and saturation.
    obtain ⟨t1, t2⟩ := cast_div_bounds (B * 2 ^ bucket) (n := 2 ^ 256) (by positivity) h256
    have hBK : ((B * 2 ^ bucket : ℕ) : ℝ) = (B : ℝ) * 2 ^ bucket := by push_cast; rfl
    rw [hBK] at t1 t2
    have hβ : (B : ℝ) = (B : ℝ) / ((2 ^ 448 : ℕ) : ℝ) * M * M := by
      rw [hNnat]
      field_simp
    have hβ0 : 0 ≤ (B : ℝ) / ((2 ^ 448 : ℕ) : ℝ) := by positivity
    rw [hβ] at t1 t2
    generalize (B : ℝ) / ((2 ^ 448 : ℕ) : ℝ) = β at hβ1 hβ2 hβ0 t1 t2
    generalize hTdef : B * 2 ^ bucket / 2 ^ 256 = T at t1 t2 ⊢
    generalize (2 : ℝ) ^ bucket = K at hK1 hK2 t1 t2 ⊢
    have t1' : (T : ℝ) * 2 ^ 32 ≤ β * M * K := by
      have h : (T : ℝ) * 2 ^ 32 * M ≤ β * M * K * M := by linarith
      exact le_of_mul_le_mul_right h hM0
    have t2' : β * M * K < ((T : ℝ) + 1) * 2 ^ 32 := by
      have h : β * M * K * M < ((T : ℝ) + 1) * 2 ^ 32 * M := by linarith
      exact lt_of_mul_lt_mul_right h hM0.le
    have hKβ : K * β ≤ K * E := mul_le_mul_of_nonneg_left hβ1 (by linarith)
    have hKE : K * E ≤ K * β + 2 ^ 32 / M := by
      have h1 : K * E ≤ K * (β + 106347 * (1 / M)) :=
        mul_le_mul_of_nonneg_left hβ2 (by linarith)
      have h2 : K * (106347 * (1 / M)) ≤ 2 ^ 15 * (2 ^ 17 * (1 / M)) :=
        mul_le_mul hK2 (mul_le_mul_of_nonneg_right (by norm_num) hε0.le) (by positivity)
          (by norm_num)
      have h3 : (2 : ℝ) ^ 15 * (2 ^ 17 * (1 / M)) = 2 ^ 32 / M := by ring
      linarith
    have hsat : (((2 ^ 192 - 1 : ℕ)) : ℝ) = M / 2 ^ 32 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), ← h192]
      norm_cast
    rw [h192, h190]
    have hTle : ((min (2 ^ 192 - 1) T : ℕ) : ℝ) ≤ T := by exact_mod_cast min_le_right _ _
    have hSle : ((min (2 ^ 192 - 1) T : ℕ) : ℝ) ≤ M / 2 ^ 32 - 1 := by
      rw [← hsat]
      exact_mod_cast min_le_left _ _
    have hD0 : (0 : ℝ) < M / 2 ^ 32 := by positivity
    have hcast : ((min (2 ^ 192 - 1) T : ℕ) : ℝ) = min (M / 2 ^ 32 - 1) (T : ℝ) := by
      rw [← hsat]
      exact_mod_cast rfl
    generalize ((min (2 ^ 192 - 1) T : ℕ) : ℝ) = S at hTle hSle hcast ⊢
    constructor
    · refine le_min ?_ ?_
      · rw [div_le_one hD0]
        linarith
      · rw [div_le_iff₀ hD0]
        have h : K * β * (M / 2 ^ 32) = β * M * K / 2 ^ 32 := by ring
        have h2 : (T : ℝ) ≤ β * M * K / 2 ^ 32 := by
          rw [le_div_iff₀ (by positivity)]
          exact t1'
        have h3 := mul_le_mul_of_nonneg_right hKβ hD0.le
        linarith
    · have hadd : S / (M / 2 ^ 32) + 2 ^ 34 / M = (S + 4) / (M / 2 ^ 32) := by
        field_simp
        ring
      rw [hadd, le_div_iff₀ hD0, hcast]
      rcases le_total (M / 2 ^ 32 - 1) (T : ℝ) with hc | hc
      · rw [min_eq_left hc]
        have h := mul_le_mul_of_nonneg_right (min_le_left 1 (K * E)) hD0.le
        linarith
      · rw [min_eq_right hc]
        have h := mul_le_mul_of_nonneg_right (min_le_right 1 (K * E)) hD0.le
        have h2 := mul_le_mul_of_nonneg_right hKE hD0.le
        have h3 : (K * β + 2 ^ 32 / M) * (M / 2 ^ 32) = β * M * K / 2 ^ 32 + 1 := by
          field_simp
        have h4 : β * M * K / 2 ^ 32 < (T : ℝ) + 1 := by
          rw [div_lt_iff₀ (by positivity)]
          exact t2'
        linarith

end SigabaNeo.Lattices.GPU.Trapdoor

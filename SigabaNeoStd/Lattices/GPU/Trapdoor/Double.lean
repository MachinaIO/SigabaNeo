import SigabaNeoStd.Lattices.GPU.Trapdoor.FastExp
import SigabaNeoStd.Lattices.GPU.Trapdoor.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A deterministic double-precision model of the fast exponential filter

`FastExp` describes the fast path of `compare` in `cuda/gaussian.cuh` as a relation: every
operation may return any value within a directed relative error. This file fixes one outcome.
`down` and `up` round a real number to 53 significant binary bits, toward minus and plus
infinity, with an unbounded exponent. `expBounds lo hi` runs the five Taylor steps and the
fourteen squarings of `compare` with these two functions in place of `__dmul_rd`, `__dmul_ru`,
`__fma_rd` and `__fma_ru`.

The compile-time products `c * 0x1.0000000000004p0` and `c * 0x1.ffffffffffff8p-1` with
`c = 0x1.921fb54442d18p-13 / k` are round-to-nearest double constants. They enter as their
IEEE 754 words `coeffUp k` and `coeffDown k`, decoded by `bits`. Both guard factors differ from
one by `2^-50`: the upper one is `1 + 4 * 2^-52` and the lower one is `1 - 8 * 2^-53`.
`Pi.piUp_bounds` shows that each word lies on the correct side of `π / (16384 * k)` within a
relative `2^-47`.

This is a numerical model for the normal range. It has no subnormal numbers, overflow or
special values, and it is not derived from the compiled PTX. `expBounds_run` shows that the
model is an instance of `FastExp`, and `expBounds_grid` that its lower bound is a multiple of
`2^-52` after any scaling by a power of two that brings it to one or above.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Double

open Real

/-- The spacing of the 53-bit numbers in the binade of `x`: `2 ^ (⌊log₂ x⌋ - 52)`. -/
noncomputable def ulp (x : ℝ) : ℝ := (2 : ℝ) ^ (Int.log 2 x - 52)

/-- `x` rounded toward minus infinity to 53 significant bits. -/
noncomputable def down (x : ℝ) : ℝ := (⌊x / ulp x⌋ : ℝ) * ulp x

/-- `x` rounded toward plus infinity to 53 significant bits. -/
noncomputable def up (x : ℝ) : ℝ := (⌈x / ulp x⌉ : ℝ) * ulp x

theorem ulp_pos (x : ℝ) : 0 < ulp x := zpow_pos (by norm_num) _

/-- A positive number is at least `2^52` spacings of its binade. -/
theorem ulp_le {x : ℝ} (hx : 0 < x) : ulp x * 2 ^ 52 ≤ x := by
  have h := Int.zpow_log_le_self (b := 2) (by norm_num) hx
  have e : ulp x * 2 ^ 52 = (2 : ℝ) ^ Int.log 2 x := by
    rw [ulp, zpow_sub₀ (by norm_num)]
    norm_num
  rw [e]
  exact_mod_cast h

/-- A number lies below `2^53` spacings of its binade. -/
theorem lt_ulp (x : ℝ) : x < ulp x * 2 ^ 53 := by
  have h := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) x
  have e : ulp x * 2 ^ 53 = (2 : ℝ) ^ (Int.log 2 x + 1) := by
    rw [ulp, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num)]
    norm_num
    ring
  rw [e]
  exact_mod_cast h

theorem down_le (x : ℝ) : down x ≤ x := by
  have h := Int.floor_le (x / ulp x)
  rwa [le_div_iff₀ (ulp_pos x)] at h

theorem lt_down_add (x : ℝ) : x < down x + ulp x := by
  have h := Int.lt_floor_add_one (x / ulp x)
  rw [div_lt_iff₀ (ulp_pos x)] at h
  rw [down]
  linarith

theorem le_up (x : ℝ) : x ≤ up x := by
  have h := Int.le_ceil (x / ulp x)
  rwa [div_le_iff₀ (ulp_pos x)] at h

theorem up_lt_add (x : ℝ) : up x < x + ulp x := by
  have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (x / ulp x)) (ulp_pos x)
  rw [add_mul, div_mul_cancel₀ _ (ulp_pos x).ne', one_mul] at h
  exact h

@[simp] theorem down_zero : down 0 = 0 := by simp [down]

@[simp] theorem up_zero : up 0 = 0 := by simp [up]

/-- Rounding down loses at most a relative `2^-52`. -/
theorem down_bounds {x : ℝ} (hx : 0 ≤ x) : RoundDown (1 / 2 ^ 52) x (down x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [RoundDown]
  · have h1 := ulp_le hx
    have h2 := lt_down_add x
    refine ⟨?_, down_le x⟩
    linarith

/-- Rounding up adds at most a relative `2^-52`. -/
theorem up_bounds {x : ℝ} (hx : 0 ≤ x) : RoundUp (1 / 2 ^ 52) x (up x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [RoundUp]
  · have h1 := ulp_le hx
    have h2 := up_lt_add x
    refine ⟨le_up x, ?_⟩
    linarith

/-- A rounded value that reaches one after scaling by `2^k` is then a multiple of `2^-52`. -/
theorem down_grid {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ down x * 2 ^ k) :
    ∃ m : ℕ, down x * 2 ^ k = m / 2 ^ 52 := by
  have hu := ulp_pos x
  have hn : 0 ≤ ⌊x / ulp x⌋ := Int.floor_nonneg.mpr (div_nonneg hx hu.le)
  -- the exponent of the binade is at least `-k`
  have hlt : (1 : ℝ) < (2 : ℝ) ^ (Int.log 2 x + 1 + k) := by
    have h1 : x * 2 ^ k < ulp x * 2 ^ 53 * 2 ^ k :=
      mul_lt_mul_of_pos_right (lt_ulp x) (by positivity)
    have h2 : down x * 2 ^ k ≤ x * 2 ^ k :=
      mul_le_mul_of_nonneg_right (down_le x) (by positivity)
    have e : ulp x * 2 ^ 53 * 2 ^ k = (2 : ℝ) ^ (Int.log 2 x + 1 + k) := by
      rw [ulp, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
        zpow_natCast]
      norm_num
      ring
    linarith
  have hj : 0 ≤ Int.log 2 x + k := by
    have h0 : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (Int.log 2 x + 1 + k) := by simpa using hlt
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h0
    omega
  obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨j, hj'⟩ := Int.eq_ofNat_of_zero_le hj
  refine ⟨n * 2 ^ j, ?_⟩
  have e : ulp x * 2 ^ k = (2 : ℝ) ^ j / 2 ^ 52 := by
    have : (2 : ℝ) ^ j = (2 : ℝ) ^ (Int.log 2 x + (k : ℤ)) := by rw [hj', zpow_natCast]
    rw [this, ulp, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast]
    norm_num
    ring
  rw [down, hn', mul_assoc, e]
  push_cast
  ring

/-- The value of a positive normal double with IEEE 754 word `w` and biased exponent at most
1075. -/
noncomputable def bits (w : ℕ) : ℝ := ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) / 2 ^ (1075 - w / 2 ^ 52)

/-- The word of `(0x1.921fb54442d18p-13 / k) * 0x1.0000000000004p0`, rounded to nearest at
each of the two compile-time operations, for the loop index `k`. -/
def coeffUp : ℕ → ℕ
  | 1 => 0x3f2921fb54442d1e
  | 2 => 0x3f1921fb54442d1e
  | 3 => 0x3f10c152382d7369
  | 4 => 0x3f0921fb54442d1e
  | _ => 0x3f041b2f769cf0e5

/-- The word of `(0x1.921fb54442d18p-13 / k) * 0x1.ffffffffffff8p-1`, rounded to nearest at
each of the two compile-time operations, for the loop index `k`. -/
def coeffDown : ℕ → ℕ
  | 1 => 0x3f2921fb54442d12
  | 2 => 0x3f1921fb54442d12
  | 3 => 0x3f10c152382d7361
  | 4 => 0x3f0921fb54442d12
  | _ => 0x3f041b2f769cf0db

/-- One iteration of the Taylor loop with index `k` on the state `(l, h)`. -/
noncomputable def step (lo hi : ℝ) (k : ℕ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (down (1 - up (hi * bits (coeffUp k)) * s.2), up (1 - down (lo * bits (coeffDown k)) * s.1))

/-- One directed squaring of both bounds. -/
noncomputable def square (s : ℝ × ℝ) : ℝ × ℝ := (down (s.1 * s.1), up (s.2 * s.2))

/-- The five unrolled Taylor steps `k = 5, 4, 3, 2, 1` from the initial state `(0, 1)`. -/
noncomputable def taylor (lo hi : ℝ) : ℝ × ℝ :=
  step lo hi 1 (step lo hi 2 (step lo hi 3 (step lo hi 4 (step lo hi 5 (0, 1)))))

/-- The lower and upper bound that `compare` computes for the interval `[lo, hi]`. -/
noncomputable def expBounds (lo hi : ℝ) : ℝ × ℝ := square^[14] (taylor lo hi)

/-- A relative `2^-52` is within the `2^-51` that `FastExp` allows. -/
private theorem roundDown_weaken {x r : ℝ} (hx : 0 ≤ x) (h : RoundDown (1 / 2 ^ 52) x r) :
    RoundDown (1 / 2 ^ 51) x r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  linarith

private theorem roundUp_weaken {x r : ℝ} (hx : 0 ≤ x) (h : RoundUp (1 / 2 ^ 52) x r) :
    RoundUp (1 / 2 ^ 51) x r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  linarith

/-- A constant slightly above `π / (16384 * k)` gives a valid upper multiplier. -/
private theorem up_mul {hi c : ℝ} {k : ℕ} (hk : 1 ≤ k) (hhi : 0 ≤ hi)
    (h1 : (piUp : ℝ) / 2 ^ 224 ≤ c * (16384 * (k : ℝ)))
    (h2 : c * (16384 * (k : ℝ)) * (1 + 1 / 2 ^ 52) ≤
      ((piUp : ℝ) / 2 ^ 224 - 1 / 2 ^ 224) * (1 + 1 / 2 ^ 47)) :
    RoundUp (1 / 2 ^ 47) (hi * π / (16384 * (k : ℝ))) (up (hi * c)) := by
  obtain ⟨p1, p2⟩ := piUp_bounds
  have hK : (0 : ℝ) < 16384 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hc0 : 0 ≤ c * (16384 * (k : ℝ)) := (div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans h1
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left hc0 hK
  obtain ⟨u1, u2⟩ := up_bounds (mul_nonneg hhi hc)
  have a1 : hi * π ≤ hi * (c * (16384 * (k : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hhi
  have a2 : hi * (c * (16384 * (k : ℝ)) * (1 + 1 / 2 ^ 52)) ≤ hi * (π * (1 + 1 / 2 ^ 47)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hhi
  constructor
  · rw [div_le_iff₀ hK]
    nlinarith
  · have e : hi * π / (16384 * (k : ℝ)) * (1 + 1 / 2 ^ 47) =
        hi * (π * (1 + 1 / 2 ^ 47)) / (16384 * (k : ℝ)) := by ring
    rw [e, le_div_iff₀ hK]
    nlinarith

/-- A constant slightly below `π / (16384 * k)` gives a valid lower multiplier. -/
private theorem down_mul {lo c : ℝ} {k : ℕ} (hk : 1 ≤ k) (hlo : 0 ≤ lo) (hc : 0 ≤ c)
    (h1 : c * (16384 * (k : ℝ)) ≤ (piUp : ℝ) / 2 ^ 224 - 1 / 2 ^ 224)
    (h2 : (piUp : ℝ) / 2 ^ 224 * (1 - 1 / 2 ^ 47) ≤
      c * (16384 * (k : ℝ)) * (1 - 1 / 2 ^ 52)) :
    RoundDown (1 / 2 ^ 47) (lo * π / (16384 * (k : ℝ))) (down (lo * c)) := by
  obtain ⟨p1, p2⟩ := piUp_bounds
  have hK : (0 : ℝ) < 16384 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨d1, d2⟩ := down_bounds (mul_nonneg hlo hc)
  have a1 : lo * (c * (16384 * (k : ℝ))) ≤ lo * π := mul_le_mul_of_nonneg_left (by linarith) hlo
  have a2 : lo * (π * (1 - 1 / 2 ^ 47)) ≤ lo * (c * (16384 * (k : ℝ)) * (1 - 1 / 2 ^ 52)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hlo
  constructor
  · have e : lo * π / (16384 * (k : ℝ)) * (1 - 1 / 2 ^ 47) =
        lo * (π * (1 - 1 / 2 ^ 47)) / (16384 * (k : ℝ)) := by ring
    rw [e, div_le_iff₀ hK]
    nlinarith
  · rw [le_div_iff₀ hK]
    nlinarith

/-- The guarded constants of the five loop indices bracket `π / (16384 * k)`. -/
private theorem coeff_bounds {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) {k : ℕ} (hk1 : 1 ≤ k)
    (hk5 : k ≤ 5) :
    RoundUp (1 / 2 ^ 47) (hi * π / (16384 * (k : ℝ))) (up (hi * bits (coeffUp k))) ∧
      RoundDown (1 / 2 ^ 47) (lo * π / (16384 * (k : ℝ))) (down (lo * bits (coeffDown k))) := by
  have hb : ∀ w, 0 ≤ bits w := fun w => div_nonneg (Nat.cast_nonneg _) (by positivity)
  interval_cases k
  all_goals
    refine ⟨up_mul hk1 hhi ?_ ?_, down_mul hk1 hlo (hb _) ?_ ?_⟩ <;>
      norm_num [bits, coeffUp, coeffDown, piUp]

/-- The scaled argument of step `k` lies in `[0, 1/64]`. -/
private theorem arg_bounds {v : ℝ} (h0 : 0 ≤ v) (h64 : v ≤ 64) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ v * π / (16384 * (k : ℝ)) ∧ v * π / (16384 * (k : ℝ)) ≤ 1 / 64 := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hπ := pi_pos
  have h4 := pi_le_four
  have hv : v * π ≤ 64 * 4 := mul_le_mul h64 h4 hπ.le (by norm_num)
  refine ⟨div_nonneg (mul_nonneg h0 hπ.le) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The range that the Taylor state keeps. -/
private def Bounded (s : ℝ × ℝ) : Prop := 0 ≤ s.1 ∧ s.1 ≤ 1 ∧ 0 ≤ s.2 ∧ s.2 ≤ 2

/-- One model step is a `TaylorStep` and keeps the state in range. -/
private theorem step_spec {lo hi : ℝ} (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 64) {k : ℕ}
    (hk1 : 1 ≤ k) (hk5 : k ≤ 5) {s : ℝ × ℝ} (hs : Bounded s) :
    TaylorStep lo hi k s.1 s.2 (step lo hi k s).1 (step lo hi k s).2 ∧
      Bounded (step lo hi k s) := by
  obtain ⟨hl0, hl1, hh0, hh2⟩ := hs
  obtain ⟨ha, hb⟩ := coeff_bounds hlo (hlo.trans hle) hk1 hk5 (lo := lo) (hi := hi)
  obtain ⟨x0, x1⟩ := arg_bounds (hlo.trans hle) hhi hk1
  obtain ⟨y0, y1⟩ := arg_bounds hlo (hle.trans hhi) hk1
  set a := up (hi * bits (coeffUp k)) with ha'
  set b := down (lo * bits (coeffDown k)) with hb'
  set X := hi * π / (16384 * (k : ℝ))
  set Y := lo * π / (16384 * (k : ℝ))
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have a0 : 0 ≤ a := x0.trans a1
  have a32 : a ≤ 1 / 32 := by linarith
  have b0 : 0 ≤ b := (mul_nonneg y0 (by norm_num)).trans b1
  have b64 : b ≤ 1 / 64 := b2.trans y1
  have ah0 : 0 ≤ a * s.2 := mul_nonneg a0 hh0
  have ah1 : a * s.2 ≤ 1 / 32 * 2 := mul_le_mul a32 hh2 hh0 (by norm_num)
  have bl0 : 0 ≤ b * s.1 := mul_nonneg b0 hl0
  have bl1 : b * s.1 ≤ 1 / 64 * 1 := mul_le_mul b64 hl1 hl0 (by norm_num)
  have px : 0 ≤ 1 - a * s.2 := by linarith
  have py : 0 ≤ 1 - b * s.1 := by linarith
  have dl := down_bounds px
  have uh := up_bounds py
  refine ⟨⟨a, b, ⟨a1, a2⟩, ⟨b1, b2⟩, roundDown_weaken px dl, roundUp_weaken py uh⟩, ?_⟩
  obtain ⟨d1, d2⟩ := dl
  obtain ⟨u1, u2⟩ := uh
  have d0 : 0 ≤ (1 - a * s.2) * (1 - 1 / 2 ^ 52) := mul_nonneg px (by norm_num)
  have u3 : (1 - b * s.1) * (1 + 1 / 2 ^ 52) ≤ 1 * (1 + 1 / 2 ^ 52) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [step, ← ha', ← hb'] <;> linarith

/-- The model squarings form a `SquareRun`. -/
private theorem square_run : ∀ (n : ℕ) (s : ℝ × ℝ),
    SquareRun n s.1 s.2 (square^[n] s).1 (square^[n] s).2
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, s => by
    refine ⟨(square s).1, (square s).2, ⟨?_, ?_⟩, ?_⟩
    · exact roundDown_weaken (mul_self_nonneg _) (down_bounds (mul_self_nonneg _))
    · exact roundUp_weaken (mul_self_nonneg _) (up_bounds (mul_self_nonneg _))
    · rw [Function.iterate_succ_apply]
      exact square_run n (square s)

/-- The model is one of the outcomes that `FastExp` allows. -/
theorem expBounds_run {lo hi : ℝ} (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 64) :
    FastExp lo hi (expBounds lo hi).1 (expBounds lo hi).2 := by
  have i6 : Bounded (0, 1) := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨s5, i5⟩ := step_spec hlo hle hhi (k := 5) (by norm_num) (by norm_num) i6
  obtain ⟨s4, i4⟩ := step_spec hlo hle hhi (k := 4) (by norm_num) (by norm_num) i5
  obtain ⟨s3, i3⟩ := step_spec hlo hle hhi (k := 3) (by norm_num) (by norm_num) i4
  obtain ⟨s2, i2⟩ := step_spec hlo hle hhi (k := 2) (by norm_num) (by norm_num) i3
  obtain ⟨s1, -⟩ := step_spec hlo hle hhi (k := 1) (by norm_num) (by norm_num) i2
  exact ⟨(taylor lo hi).1, (taylor lo hi).2, ⟨_, _, _, _, _, _, _, _, s5, s4, s3, s2, s1⟩,
    square_run 14 (taylor lo hi)⟩

/-- The lower bound of the model, scaled by a power of two to one or above, is a multiple of
`2^-52`. The interval hypotheses are not needed: the last operation is a rounded square. -/
theorem expBounds_grid {lo hi : ℝ} (_hlo : 0 ≤ lo) (_hle : lo ≤ hi) (_hhi : hi ≤ 64) (k : ℕ)
    (hk : 1 ≤ (expBounds lo hi).1 * 2 ^ k) : ∃ m : ℕ, (expBounds lo hi).1 * 2 ^ k = m / 2 ^ 52 := by
  have e : (expBounds lo hi).1 =
      down ((square^[13] (taylor lo hi)).1 * (square^[13] (taylor lo hi)).1) := by
    rw [expBounds, Function.iterate_succ_apply']
    rfl
  rw [e] at hk ⊢
  exact down_grid (mul_self_nonneg _) k hk

end SigabaNeo.Lattices.GPU.Trapdoor.Double

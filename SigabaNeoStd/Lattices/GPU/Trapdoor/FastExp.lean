import SigabaNeoStd.Lattices.GPU.Trapdoor.FastTaylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The directed-rounding exponential filter of the CUDA trapdoor sampler

`compare` in `cuda/gaussian.cuh` encloses `exp (-π u)` for `lo ≤ u ≤ hi` between two doubles
before it touches the exact fixed-point cutoff. Five unrolled Horner steps evaluate the Taylor
polynomials of degree five and four at `π u / 16384`, and fourteen squarings undo the range
reduction.

This file models that computation over the real numbers. Every floating-point operation is
replaced by its exact value together with a directed relative error:

* the two multiplier arguments of step `k` are `hi * π / (16384 * k)` rounded up and
  `lo * π / (16384 * k)` rounded down, each within a relative `2^-47`. This covers the
  compile-time constant, its two-ulp guard factor and the directed product.
* every fused multiply-add and every squaring is rounded in its direction within a relative
  `2^-51`.

`FastExp lo hi l h` states that `l` and `h` are a possible outcome. `FastExp.encloses` proves
`0 < l ≤ exp (-π u) ≤ h` for every `0 ≤ lo ≤ u ≤ hi ≤ 64`, whatever the width of the interval.
`FastExp.narrow` proves `h ≤ (1 + 2^-19) l` when `hi - lo ≤ 2^-40`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Real

/-- `r` is the nonnegative value `x` rounded down with relative error at most `ε`. -/
def RoundDown (ε x r : ℝ) : Prop := x * (1 - ε) ≤ r ∧ r ≤ x

/-- `r` is the nonnegative value `x` rounded up with relative error at most `ε`. -/
def RoundUp (ε x r : ℝ) : Prop := x ≤ r ∧ r ≤ x * (1 + ε)

/-- One iteration of the Taylor loop with index `k`. The state `(l, h)` becomes `(l', h')`.
The multipliers `a` and `b` are the directed products of `hi` and `lo` with the guarded
constant `π / (16384 * k)`. -/
def TaylorStep (lo hi : ℝ) (k : ℕ) (l h l' h' : ℝ) : Prop :=
  ∃ a b : ℝ, RoundUp (1 / 2 ^ 47) (hi * π / (16384 * (k : ℝ))) a ∧
    RoundDown (1 / 2 ^ 47) (lo * π / (16384 * (k : ℝ))) b ∧
    RoundDown (1 / 2 ^ 51) (1 - a * h) l' ∧ RoundUp (1 / 2 ^ 51) (1 - b * l) h'

/-- The five unrolled Taylor steps `k = 5, 4, 3, 2, 1` from the initial state `(0, 1)`. -/
def TaylorRun (lo hi l h : ℝ) : Prop :=
  ∃ l5 h5 l4 h4 l3 h3 l2 h2 : ℝ, TaylorStep lo hi 5 0 1 l5 h5 ∧
    TaylorStep lo hi 4 l5 h5 l4 h4 ∧ TaylorStep lo hi 3 l4 h4 l3 h3 ∧
    TaylorStep lo hi 2 l3 h3 l2 h2 ∧ TaylorStep lo hi 1 l2 h2 l h

/-- One directed squaring of both bounds. -/
def SquareStep (l h l' h' : ℝ) : Prop :=
  RoundDown (1 / 2 ^ 51) (l * l) l' ∧ RoundUp (1 / 2 ^ 51) (h * h) h'

/-- `n` successive directed squarings from `(l0, h0)` to `(l, h)`. -/
def SquareRun : ℕ → ℝ → ℝ → ℝ → ℝ → Prop
  | 0, l0, h0, l, h => l = l0 ∧ h = h0
  | n + 1, l0, h0, l, h => ∃ l1 h1 : ℝ, SquareStep l0 h0 l1 h1 ∧ SquareRun n l1 h1 l h

/-- The bounds `(l, h)` produced by `compare` for the interval `[lo, hi]`: five Taylor steps
followed by fourteen squarings. -/
def FastExp (lo hi l h : ℝ) : Prop :=
  ∃ l0 h0 : ℝ, TaylorRun lo hi l0 h0 ∧ SquareRun 14 l0 h0 l h

/-- The loop invariant of the Taylor steps. `α` and `β` are the exact Horner values at a
reference point, `l` and `h` enclose them and stay within `D` of them. -/
private def Inv (D α β l h : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ l ∧ l ≤ α ∧ α - D ≤ l ∧ β ≤ h ∧ h ≤ β + D

/-- One Taylor step in terms of the exact arguments `q ≤ s ≤ p` for `lo`, the reference
point and `hi`. The error budget `D` absorbs the argument width `w` and all roundings. -/
private theorem step_core {p q s a b l h α β l' h' w D : ℝ}
    (hq : 0 ≤ q) (hqs : q ≤ s) (hsp : s ≤ p) (hp : p ≤ 1 / 64) (hw : p - q ≤ w)
    (ha : RoundUp (1 / 2 ^ 47) p a) (hb : RoundDown (1 / 2 ^ 47) q b)
    (hl' : RoundDown (1 / 2 ^ 51) (1 - a * h) l') (hh' : RoundUp (1 / 2 ^ 51) (1 - b * l) h')
    (hD1 : D ≤ 1) (hD : 1 / 2 ^ 51 + 1 / 2 ^ 52 + w + D / 64 ≤ D) (inv : Inv D α β l h) :
    Inv D (1 - s * β) (1 - s * α) l' h' ∧ 1 / 2 ≤ l' := by
  obtain ⟨hα0, hα1, hβ0, hβ1, hl0, hlα, hlD, hβh, hhD⟩ := inv
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hl1, hl2⟩ := hl'
  obtain ⟨hh1, hh2⟩ := hh'
  have hs0 : 0 ≤ s := hq.trans hqs
  have hp0 : 0 ≤ p := hs0.trans hsp
  have hw0 : 0 ≤ w := by linarith
  have hD0 : 0 ≤ D := by linarith
  have ha0 : 0 ≤ a := hp0.trans ha1
  have ha32 : a ≤ 1 / 32 := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hh0 : 0 ≤ h := hβ0.trans hβh
  have hh2' : h ≤ 2 := by linarith
  have hsβ0 : 0 ≤ s * β := mul_nonneg hs0 hβ0
  have hsβ1 : s * β ≤ 1 / 64 * 1 := mul_le_mul (hsp.trans hp) hβ1 hβ0 (by norm_num)
  have hsα0 : 0 ≤ s * α := mul_nonneg hs0 hα0
  have hsα1 : s * α ≤ 1 / 64 * 1 := mul_le_mul (hsp.trans hp) hα1 hα0 (by norm_num)
  -- lower bound
  have h0 : 0 ≤ a * h := mul_nonneg ha0 hh0
  have h1 : s * β ≤ a * h := mul_le_mul (hsp.trans ha1) hβh hβ0 ha0
  have h2 : a * h ≤ 1 / 32 * 2 := mul_le_mul ha32 hh2' hh0 (by norm_num)
  have h3 : a * h ≤ p * (1 + 1 / 2 ^ 47) * (β + D) :=
    mul_le_mul ha2 hhD hh0 (by linarith)
  have h4 : (p - s) * β ≤ w * 1 := mul_le_mul (by linarith) hβ1 hβ0 hw0
  have h5 : p * (1 / 2 ^ 47 * (β + D) + D) ≤ 1 / 64 * (2 / 2 ^ 47 + D) :=
    mul_le_mul hp (by linarith) (by linarith) (by norm_num)
  have h6 : a * h ≤ s * β + w + 1 / 64 * (2 / 2 ^ 47 + D) := by
    have e : p * (1 + 1 / 2 ^ 47) * (β + D) =
        (p - s) * β + s * β + p * (1 / 2 ^ 47 * (β + D) + D) := by ring
    linarith
  have h7 : 1 - a * h - 1 / 2 ^ 51 ≤ l' := by
    have e : (1 - a * h) * (1 - 1 / 2 ^ 51) = 1 - a * h - 1 / 2 ^ 51 + 1 / 2 ^ 51 * (a * h) := by
      ring
    have : 0 ≤ 1 / 2 ^ 51 * (a * h) := mul_nonneg (by norm_num) h0
    linarith
  -- upper bound
  have g0 : 0 ≤ b * l := mul_nonneg hb0 hl0
  have g1 : b * l ≤ s * α := mul_le_mul (hb2.trans hqs) hlα hl0 hs0
  have g2 : q * (1 - 1 / 2 ^ 47) * l ≤ b * l := mul_le_mul_of_nonneg_right hb1 hl0
  have g3 : q * (1 - 1 / 2 ^ 47) * (α - D) ≤ q * (1 - 1 / 2 ^ 47) * l :=
    mul_le_mul_of_nonneg_left hlD (by linarith)
  have g4 : (s - q) * α ≤ w * 1 := mul_le_mul (by linarith) hα1 hα0 hw0
  have g5 : q * (1 / 2 ^ 47 * α + (1 - 1 / 2 ^ 47) * D) ≤ 1 / 64 * (1 / 2 ^ 47 + D) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have g6 : s * α - w - 1 / 64 * (1 / 2 ^ 47 + D) ≤ b * l := by
    have e : q * (1 - 1 / 2 ^ 47) * (α - D) =
        s * α - (s - q) * α - q * (1 / 2 ^ 47 * α + (1 - 1 / 2 ^ 47) * D) := by ring
    linarith
  have g7 : h' ≤ 1 - b * l + 1 / 2 ^ 51 := by
    have e : (1 - b * l) * (1 + 1 / 2 ^ 51) = 1 - b * l + 1 / 2 ^ 51 - 1 / 2 ^ 51 * (b * l) := by
      ring
    have : 0 ≤ 1 / 2 ^ 51 * (b * l) := mul_nonneg (by norm_num) g0
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith

/-- `step_core` for the arguments of `TaylorStep`, with reference point `t / k`. -/
private theorem taylorStep_inv {lo hi t w D : ℝ} {k : ℕ} {l h l' h' α β : ℝ} (hk : 1 ≤ k)
    (hlo : 0 ≤ lo) (ht1 : lo * π / 16384 ≤ t) (ht2 : t ≤ hi * π / 16384) (hhi : hi ≤ 64)
    (hw : (hi - lo) * π / 16384 ≤ w) (hD1 : D ≤ 1)
    (hD : 1 / 2 ^ 51 + 1 / 2 ^ 52 + w + D / 64 ≤ D) (step : TaylorStep lo hi k l h l' h')
    (inv : Inv D α β l h) :
    Inv D (1 - t / (k : ℝ) * β) (1 - t / (k : ℝ) * α) l' h' ∧ 1 / 2 ≤ l' := by
  obtain ⟨a, b, ha, hb, hl', hh'⟩ := step
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ (k : ℝ) := by linarith
  rw [← div_div] at ha hb
  have hY0 : 0 ≤ lo * π / 16384 := div_nonneg (mul_nonneg hlo pi_pos.le) (by norm_num)
  have hX : hi * π / 16384 ≤ 1 / 64 := by
    have h1 : hi * π ≤ 64 * π := mul_le_mul_of_nonneg_right hhi pi_pos.le
    have h2 := pi_le_four
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hX0 : 0 ≤ hi * π / 16384 := (hY0.trans ht1).trans ht2
  have hXY : 0 ≤ (hi - lo) * π / 16384 := by
    have e : (hi - lo) * π / 16384 = hi * π / 16384 - lo * π / 16384 := by ring
    linarith
  refine step_core (div_nonneg hY0 hK0) (div_le_div_of_nonneg_right ht1 hK0)
    (div_le_div_of_nonneg_right ht2 hK0) ((div_le_self hX0 hK).trans hX) ?_ ha hb hl' hh'
    hD1 hD inv
  have e : hi * π / 16384 / (k : ℝ) - lo * π / 16384 / (k : ℝ) =
      (hi - lo) * π / 16384 / (k : ℝ) := by ring
  rw [e]
  exact (div_le_self hXY hK).trans hw

/-- The Taylor steps against the exact polynomials at any reference point `t` between the
scaled interval ends. The lower bound `l` lies within `D` below the degree-five polynomial and
the upper bound `h` within `D` above the degree-four polynomial, where `D ≤ 1` is any budget
with `2^-51 + 2^-52 + w + D / 64 ≤ D` for the scaled width `w`. -/
theorem TaylorRun.bounds {lo hi t w D l h : ℝ} (hlo : 0 ≤ lo) (ht1 : lo * π / 16384 ≤ t)
    (ht2 : t ≤ hi * π / 16384) (hhi : hi ≤ 64) (hw : (hi - lo) * π / 16384 ≤ w)
    (hD1 : D ≤ 1) (hD : 1 / 2 ^ 51 + 1 / 2 ^ 52 + w + D / 64 ≤ D)
    (run : TaylorRun lo hi l h) :
    1 / 2 ≤ l ∧ l ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ∧
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 - D ≤ l ∧
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 ≤ h ∧
      h ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 + D := by
  obtain ⟨l5, h5, l4, h4, l3, h3, l2, h2, s5, s4, s3, s2, s1⟩ := run
  have hD0 : 0 ≤ D := by
    have e : (hi - lo) * π / 16384 = hi * π / 16384 - lo * π / 16384 := by ring
    linarith
  have i6 : Inv D 0 1 0 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨i5, -⟩ := taylorStep_inv (by norm_num) hlo ht1 ht2 hhi hw hD1 hD s5 i6
  obtain ⟨i4, -⟩ := taylorStep_inv (by norm_num) hlo ht1 ht2 hhi hw hD1 hD s4 i5
  obtain ⟨i3, -⟩ := taylorStep_inv (by norm_num) hlo ht1 ht2 hhi hw hD1 hD s3 i4
  obtain ⟨i2, -⟩ := taylorStep_inv (by norm_num) hlo ht1 ht2 hhi hw hD1 hD s2 i3
  obtain ⟨i1, hl⟩ := taylorStep_inv (by norm_num) hlo ht1 ht2 hhi hw hD1 hD s1 i2
  obtain ⟨-, -, -, -, -, hlα, hlD, hβh, hhD⟩ := i1
  have e5 : 1 - t / ((1 : ℕ) : ℝ) * (1 - t / ((2 : ℕ) : ℝ) * (1 - t / ((3 : ℕ) : ℝ) *
      (1 - t / ((4 : ℕ) : ℝ) * (1 - t / ((5 : ℕ) : ℝ) * 1)))) =
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 := by
    push_cast; ring
  have e4 : 1 - t / ((1 : ℕ) : ℝ) * (1 - t / ((2 : ℕ) : ℝ) * (1 - t / ((3 : ℕ) : ℝ) *
      (1 - t / ((4 : ℕ) : ℝ) * (1 - t / ((5 : ℕ) : ℝ) * 0)))) =
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
    push_cast; ring
  rw [e5] at hlα hlD
  rw [e4] at hβh hhD
  exact ⟨hl, hlα, hlD, hβh, hhD⟩

/-- Directed squarings keep an enclosure: `T` between the inputs gives `T ^ 2 ^ n` between
the outputs. -/
theorem SquareRun.encloses : ∀ (n : ℕ) {l0 h0 l h T : ℝ}, SquareRun n l0 h0 l h →
    0 ≤ l0 → l0 ≤ T → T ≤ h0 → l ≤ T ^ 2 ^ n ∧ T ^ 2 ^ n ≤ h
  | 0, l0, h0, l, h, T, run, _, h1, h2 => by
    obtain ⟨rfl, rfl⟩ := run
    simpa using ⟨h1, h2⟩
  | n + 1, l0, h0, l, h, T, run, h0', h1, h2 => by
    obtain ⟨l1, h1', ⟨⟨d1, d2⟩, ⟨u1, -⟩⟩, rest⟩ := run
    have hT : 0 ≤ T := h0'.trans h1
    have hl1 : 0 ≤ l1 := (mul_nonneg (mul_self_nonneg l0) (by norm_num)).trans d1
    have := SquareRun.encloses n rest hl1 (d2.trans (mul_le_mul h1 h1 h0' hT))
      ((mul_le_mul h2 h2 hT (hT.trans h2)).trans u1)
    rwa [← pow_two, ← pow_mul, ← pow_succ'] at this

/-- Directed squarings keep the lower bound positive. -/
theorem SquareRun.pos : ∀ (n : ℕ) {l0 h0 l h : ℝ}, SquareRun n l0 h0 l h → 0 < l0 → 0 < l
  | 0, _, _, _, _, run, h0 => by
    obtain ⟨rfl, rfl⟩ := run
    exact h0
  | n + 1, l0, _, _, _, run, h0 => by
    obtain ⟨l1, h1', ⟨⟨d1, -⟩, -⟩, rest⟩ := run
    exact SquareRun.pos n rest
      (lt_of_lt_of_le (mul_pos (mul_pos h0 h0) (by norm_num)) d1)

/-- Directed squarings square the ratio of the bounds, up to the factor `1 + 3 / 2^51` that
pays for both roundings of one step. -/
theorem SquareRun.ratio : ∀ (n : ℕ) {l0 h0 l h R : ℝ}, SquareRun n l0 h0 l h → 0 ≤ h0 →
    h0 * (1 + 3 / 2 ^ 51) ≤ R * l0 → 0 ≤ h ∧ h * (1 + 3 / 2 ^ 51) ≤ R ^ 2 ^ n * l
  | 0, l0, h0, l, h, R, run, h0', hr => by
    obtain ⟨rfl, rfl⟩ := run
    simpa using ⟨h0', hr⟩
  | n + 1, l0, h0, l, h, R, run, h0', hr => by
    obtain ⟨l1, h1, ⟨⟨d1, -⟩, ⟨u1, u2⟩⟩, rest⟩ := run
    have hh : 0 ≤ h0 * h0 := mul_self_nonneg h0
    have hh1 : 0 ≤ h1 := hh.trans u1
    have a1 : h1 * (1 + 3 / 2 ^ 51) ≤ h0 * h0 * (1 + 1 / 2 ^ 51) * (1 + 3 / 2 ^ 51) :=
      mul_le_mul_of_nonneg_right u2 (by norm_num)
    have a2 : h0 * h0 * ((1 + 1 / 2 ^ 51) * (1 + 3 / 2 ^ 51)) ≤
        h0 * h0 * ((1 + 3 / 2 ^ 51) * (1 + 3 / 2 ^ 51) * (1 - 1 / 2 ^ 51)) :=
      mul_le_mul_of_nonneg_left (by norm_num) hh
    have a3 : h0 * (1 + 3 / 2 ^ 51) * (h0 * (1 + 3 / 2 ^ 51)) * (1 - 1 / 2 ^ 51) ≤
        R * l0 * (R * l0) * (1 - 1 / 2 ^ 51) :=
      mul_le_mul_of_nonneg_right
        (mul_self_le_mul_self (mul_nonneg h0' (by norm_num)) hr) (by norm_num)
    have a4 : R * R * (l0 * l0 * (1 - 1 / 2 ^ 51)) ≤ R * R * l1 :=
      mul_le_mul_of_nonneg_left d1 (mul_self_nonneg R)
    have a5 : h1 * (1 + 3 / 2 ^ 51) ≤ R * R * l1 := by
      have e1 : h0 * h0 * (1 + 1 / 2 ^ 51) * (1 + 3 / 2 ^ 51) =
          h0 * h0 * ((1 + 1 / 2 ^ 51) * (1 + 3 / 2 ^ 51)) := by ring
      have e2 : h0 * h0 * ((1 + 3 / 2 ^ 51) * (1 + 3 / 2 ^ 51) * (1 - 1 / 2 ^ 51)) =
          h0 * (1 + 3 / 2 ^ 51) * (h0 * (1 + 3 / 2 ^ 51)) * (1 - 1 / 2 ^ 51) := by ring
      have e3 : R * l0 * (R * l0) * (1 - 1 / 2 ^ 51) =
          R * R * (l0 * l0 * (1 - 1 / 2 ^ 51)) := by ring
      linarith
    have := SquareRun.ratio n rest hh1 a5
    rwa [← pow_two, ← pow_mul, ← pow_succ'] at this

/-- Bernoulli's inequality bounds a power of `1 + x` through the inverse power. -/
theorem one_add_pow_mul_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n * (1 - (n : ℝ) * x) ≤ 1 := by
  have hb : 1 + (n : ℝ) * (-x) ≤ (1 + -x) ^ n := one_add_mul_le_pow (by linarith) n
  have hx2 : 0 ≤ x * x := mul_self_nonneg x
  calc (1 + x) ^ n * (1 - (n : ℝ) * x) ≤ (1 + x) ^ n * (1 + -x) ^ n :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) n)
    _ = (1 - x * x) ^ n := by rw [← mul_pow]; congr 1; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by linarith)

/-- The filter is sound for every interval: its positive bounds enclose `exp (-π u)`. -/
theorem FastExp.encloses {lo hi u l h : ℝ} (hlo : 0 ≤ lo) (hu1 : lo ≤ u) (hu2 : u ≤ hi)
    (hhi : hi ≤ 64) (run : FastExp lo hi l h) :
    0 < l ∧ l ≤ Real.exp (-(π * u)) ∧ Real.exp (-(π * u)) ≤ h := by
  obtain ⟨l0, h0, taylor, squares⟩ := run
  have hπ := pi_pos
  have ht1 : lo * π / 16384 ≤ u * π / 16384 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu1 hπ.le) (by norm_num)
  have ht2 : u * π / 16384 ≤ hi * π / 16384 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu2 hπ.le) (by norm_num)
  have hX : hi * π / 16384 ≤ 1 / 64 := by
    have h1 : hi * π ≤ 64 * π := mul_le_mul_of_nonneg_right hhi hπ.le
    have h2 := pi_le_four
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hY0 : 0 ≤ lo * π / 16384 := div_nonneg (mul_nonneg hlo hπ.le) (by norm_num)
  have hw : (hi - lo) * π / 16384 ≤ 1 / 64 := by
    have e : (hi - lo) * π / 16384 = hi * π / 16384 - lo * π / 16384 := by ring
    linarith
  obtain ⟨hl, hl5, -, hh4, -⟩ :=
    TaylorRun.bounds (D := 1) hlo ht1 ht2 hhi hw le_rfl (by norm_num) taylor
  obtain ⟨e5, e4⟩ := exp_neg_taylor_four_five (t := u * π / 16384) (by linarith) (by linarith)
  have hl0 : 0 < l0 := by linarith
  have henc := SquareRun.encloses 14 squares hl0.le (hl5.trans e5) (e4.trans hh4)
  have e : Real.exp (-(u * π / 16384)) ^ 2 ^ 14 = Real.exp (-(π * u)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e] at henc
  exact ⟨SquareRun.pos 14 squares hl0, henc⟩

/-- For a narrow interval the two bounds agree to a relative `2^-19`. -/
theorem FastExp.narrow {lo hi l h : ℝ} (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 64)
    (hn : hi - lo ≤ 1 / 2 ^ 40) (run : FastExp lo hi l h) : h ≤ (1 + 1 / 2 ^ 19) * l := by
  obtain ⟨l0, h0, taylor, squares⟩ := run
  have hπ := pi_pos
  have ht1 : lo * π / 16384 ≤ hi * π / 16384 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hπ.le) (by norm_num)
  have hX : hi * π / 16384 ≤ 1 / 64 := by
    have h1 : hi * π ≤ 64 * π := mul_le_mul_of_nonneg_right hhi hπ.le
    have h2 := pi_le_four
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hX0 : 0 ≤ hi * π / 16384 :=
    div_nonneg (mul_nonneg (hlo.trans hle) hπ.le) (by norm_num)
  have hw : (hi - lo) * π / 16384 ≤ 1 / 2 ^ 52 := by
    have h1 : (hi - lo) * π ≤ 1 / 2 ^ 40 * 4 :=
      mul_le_mul hn pi_le_four hπ.le (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  obtain ⟨hl, -, hl5, hh4', hh4⟩ :=
    TaylorRun.bounds (D := 1 / 2 ^ 49) hlo ht1 le_rfl hhi hw (by norm_num) (by norm_num) taylor
  have hp : (hi * π / 16384) ^ 5 ≤ (1 / 64) ^ 5 := pow_le_pow_left₀ hX0 hX 5
  have hl0 : 0 < l0 := by linarith
  have hr0 : h0 ≤ (1 + 1 / 2 ^ 35) * l0 := by
    have : (1 / 64 : ℝ) ^ 5 / 120 + 2 / 2 ^ 49 ≤ 1 / 2 ^ 35 * (1 / 2) := by norm_num
    linarith
  have hh0 : 0 ≤ h0 := by
    obtain ⟨-, e4⟩ := exp_neg_taylor_four_five hX0 (by linarith)
    have := Real.exp_pos (-(hi * π / 16384))
    linarith
  have hr1 : h0 * (1 + 3 / 2 ^ 51) ≤ (1 + 1 / 2 ^ 34) * l0 := by
    have a : h0 * (1 + 3 / 2 ^ 51) ≤ (1 + 1 / 2 ^ 35) * l0 * (1 + 3 / 2 ^ 51) :=
      mul_le_mul_of_nonneg_right hr0 (by norm_num)
    have b : (1 + 1 / 2 ^ 35) * (1 + 3 / 2 ^ 51) * l0 ≤ (1 + 1 / 2 ^ 34) * l0 :=
      mul_le_mul_of_nonneg_right (by norm_num) hl0.le
    have e : (1 + 1 / 2 ^ 35) * l0 * (1 + 3 / 2 ^ 51) =
        (1 + 1 / 2 ^ 35) * (1 + 3 / 2 ^ 51) * l0 := by ring
    linarith
  obtain ⟨hh, hr⟩ := SquareRun.ratio 14 squares hh0 hr1
  have hl' : 0 < l := SquareRun.pos 14 squares hl0
  have hb := one_add_pow_mul_le_one (x := 1 / 2 ^ 34) (by norm_num) (by norm_num) (2 ^ 14)
  have hP : (1 + 1 / 2 ^ 34 : ℝ) ^ 2 ^ 14 ≤ 1 + 1 / 2 ^ 19 := by
    have hc : (1 - ((2 ^ 14 : ℕ) : ℝ) * (1 / 2 ^ 34)) = 1 - 1 / 2 ^ 20 := by norm_num
    rw [hc] at hb
    have hd : (1 : ℝ) ≤ (1 + 1 / 2 ^ 19) * (1 - 1 / 2 ^ 20) := by norm_num
    exact le_of_mul_le_mul_right (hb.trans hd) (by norm_num)
  have h1 : h ≤ h * (1 + 3 / 2 ^ 51) := le_mul_of_one_le_right hh (by norm_num)
  exact (h1.trans hr).trans (mul_le_mul_of_nonneg_right hP hl'.le)

end SigabaNeo.Lattices.GPU.Trapdoor

import SigabaNeoStd.Lattices.GPU.Trapdoor.Source
import SigabaNeoStd.Lattices.GPU.Trapdoor.Ranges
import Mathlib.Algebra.Order.Round

/-!
# The floor hint of `GadgetStream::sample`

`sample` in `cuda/gaussian.cuh` converts the exact integer center numerator and its divisor to
`double`, divides them and takes the floor of the quotient as a hint. Two conditional
corrections against the exact integer remainder then select the floor.

`Near x r` is the rounding contract: `r` is within a relative `2^-53` of `x`. `nearest` rounds
to 53 significant bits, to nearest and with an unbounded exponent, and satisfies the contract.
Under the contract for both conversions and the division the hint is within `2^-12` of the
exact quotient whenever that quotient is at most `2^39` in absolute value. The corrections
`fix` then return the mathematical floor and remainder, the final range check of `sample` never
fires, and the distance computed from them is the integer distance recorded in `Source`.

This is a numerical model for the normal range. It has no subnormal numbers, overflow or
special values, and it is not derived from the compiled PTX.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Geometric

open SigabaNeo.Lattices.Trapdoor.MP12

/-- `r` is `x` up to a relative error of half a unit in the last of 53 bits. -/
def Near (x r : ℝ) : Prop := |r - x| ≤ |x| / 2^53

/-- `x` rounded to nearest at 53 significant bits. -/
noncomputable def nearest (x : ℝ) : ℝ :=
  if 0 ≤ x then round (x / Double.ulp x) * Double.ulp x
  else -(round (-x / Double.ulp (-x)) * Double.ulp (-x))

private theorem near_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |(round (x / Double.ulp x) : ℝ) * Double.ulp x - x| ≤ x / 2^53 := by
  rcases hx.eq_or_lt with rfl | hp
  · simp
  have hu := Double.ulp_pos x
  have e : (round (x / Double.ulp x) : ℝ) * Double.ulp x - x =
      -(x / Double.ulp x - round (x / Double.ulp x)) * Double.ulp x := by
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (x / Double.ulp x)) hu.le
  have h' := Double.ulp_le hp
  rw [e, abs_mul, abs_neg, abs_of_pos hu, le_div_iff₀ (by positivity)]
  linarith

theorem nearest_near (x : ℝ) : Near x (nearest x) := by
  unfold Near nearest
  split_ifs with h
  · rw [abs_of_nonneg h]
    exact near_nonneg h
  · have e : ∀ a : ℝ, -a - x = -(a - -x) := fun a ↦ by ring
    rw [e, abs_neg, abs_of_neg (not_le.mp h)]
    exact near_nonneg (by linarith)

/-- Two rounded operands and a rounded division lose at most a relative `2^-51`. -/
theorem hint_error {c d a e q : ℝ} (hd : 0 < d) (ha : Near c a) (he : Near d e)
    (hq : Near (a / e) q) : |q - c / d| ≤ |c / d| / 2^51 := by
  unfold Near at ha he hq
  rw [abs_of_pos hd] at he
  have he' := (abs_le.mp he).1
  have hlt : d / 2^53 < d := div_lt_self hd (by norm_num)
  have hep : 0 < e := by linarith
  have hc : |c| = |c / d| * d := by rw [abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
  have hy : a / e - c / d = ((a - c) - c / d * (e - d)) / e := by
    field_simp
    ring
  have hx := abs_nonneg (c / d)
  have h1 : |a / e - c / d| * e ≤ |c / d| * d / 2^53 + |c / d| * (d / 2^53) := by
    rw [hy, abs_div, abs_of_pos hep, div_mul_cancel₀ _ hep.ne']
    have h := abs_sub (a - c) (c / d * (e - d))
    rw [abs_mul] at h
    have h' := mul_le_mul_of_nonneg_left he hx
    rw [hc] at ha
    linarith
  have hT : |a / e - c / d| ≤ |c / d| * (5 / 2 / 2^53) := by
    have h2 : |a / e - c / d| * ((1 - 1 / 2^53) * d) ≤ |a / e - c / d| * e :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h3 : |a / e - c / d| * (1 - 1 / 2^53) * d ≤ |c / d| * (2 / 2^53) * d := by linarith
    have h4 := le_of_mul_le_mul_right h3 hd
    linarith
  have h5 := abs_sub_abs_le_abs_sub (a / e) (c / d)
  have h6 : |q - c / d| ≤ |q - a / e| + |a / e - c / d| := abs_sub_le _ _ _
  linarith

/-- The double quotient computed by `sample` for the center `c / D`. -/
def Hint (c : ℤ) (D : ℕ) (q : ℝ) : Prop :=
  ∃ a e : ℝ, Near c a ∧ Near D e ∧ Near (a / e) q

theorem hint_nearest (c : ℤ) (D : ℕ) : Hint c D (nearest (nearest c / nearest D)) :=
  ⟨_, _, nearest_near _, nearest_near _, nearest_near _⟩

/-- The hint is within `2^-12` of a center of at most `2^39` in absolute value. -/
theorem hint_close {c : ℤ} {D : ℕ} {q : ℝ} (hD : 0 < D) (h : Hint c D q)
    (hr : |(c:ℝ) / D| ≤ 2^39) : |q - (c:ℝ) / D| ≤ 1 / 2^12 := by
  obtain ⟨a, e, ha, he, hq⟩ := h
  have := hint_error (by exact_mod_cast hD) ha he hq
  linarith

/-- The two conditional corrections of `sample`, from a floor hint to floor and remainder. -/
def fix (c : ℤ) (D : ℕ) (f : ℤ) : ℤ × ℤ :=
  let s : ℤ × ℤ := if c - f * D < 0 then (f - 1, c - f * D + D) else (f, c - f * D)
  if (D:ℤ) ≤ s.2 then (s.1 + 1, s.2 - D) else s

/-- A hint off by at most one is corrected to the exact floor and remainder. -/
theorem fix_eq {c f : ℤ} {D : ℕ} (hD : 0 < D) (h : |f - c / D| ≤ 1) :
    fix c D f = (c / D, c % D) := by
  have hD' : (0:ℤ) < D := by exact_mod_cast hD
  have key : ∀ f' r' : ℤ, r' + D * f' = c → 0 ≤ r' → r' < D → (f', r') = (c / D, c % D) :=
    fun f' r' h1 h2 h3 ↦ by
      have := (Int.ediv_emod_unique hD').mpr ⟨h1, h2, h3⟩
      rw [this.1, this.2]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hr : c - f * D = c % D + (c / D - f) * D := by
    linear_combination -(Int.emod_add_mul_ediv c D)
  have h0 := Int.emod_nonneg c hD'.ne'
  have h1 := Int.emod_lt_of_pos c hD'
  have h2 : -(D:ℤ) ≤ (c / D - f) * D := by nlinarith
  have h3 : (c / D - f) * D ≤ D := by nlinarith
  unfold fix
  by_cases hn : c - f * D < 0
  · rw [ite_eq_left hn]
    dsimp only
    split_ifs <;> apply key <;> linarith
  · rw [ite_eq_right hn]
    dsimp only
    split_ifs <;> apply key <;> linarith

theorem floor_close {x q : ℝ} (h : |q - x| < 1) : |⌊q⌋ - ⌊x⌋| ≤ 1 := by
  rw [abs_lt] at h
  have h1 : ⌊x⌋ - 1 ≤ ⌊q⌋ := Int.le_floor.mpr (by push_cast; linarith [Int.floor_le x])
  have h2 : ⌊q⌋ - 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; linarith [Int.floor_le q])
  rw [abs_le]
  constructor <;> omega

/-- The integer division of `sample` is the mathematical floor of the center. -/
theorem floor_center (c : ℤ) (D : ℕ) : ⌊(c:ℝ) / D⌋ = c / D := by
  rw [Int.floor_div_natCast, Int.floor_intCast]

/-- `distance` in `sample` for the candidate `z`, from the corrected floor and remainder. -/
def distance (c : ℤ) (D : ℕ) (f z : ℤ) : ℕ :=
  ((z - (fix c D f).1) * D - (fix c D f).2).natAbs

/-- The outcome of the floor arithmetic for the hint `q`: the corrections give the exact floor
and remainder, the hint fits `int64_t`, and the distance is the exact integer one. -/
def Exact (c : ℤ) (D : ℕ) (q : ℝ) : Prop :=
  fix c D ⌊q⌋ = (c / D, c % D) ∧ |⌊q⌋| ≤ 2^39 + 1 ∧
    ∀ z, distance c D ⌊q⌋ z = (z * D - c).natAbs

/-- The final check `rem < 0 || rem >= divisor` of `sample` never fires. -/
theorem Exact.rem {c : ℤ} {D : ℕ} {q : ℝ} (hD : 0 < D) (h : Exact c D q) :
    0 ≤ (fix c D ⌊q⌋).2 ∧ (fix c D ⌊q⌋).2 < D := by
  have hD' : (0:ℤ) < D := by exact_mod_cast hD
  rw [h.1]
  exact ⟨Int.emod_nonneg c hD'.ne', Int.emod_lt_of_pos c hD'⟩

/-- The floor arithmetic of `sample` is exact for every center of at most `2^39`. -/
theorem sample_floor {c : ℤ} {D : ℕ} {q : ℝ} (hD : 0 < D) (h : Hint c D q)
    (hr : |(c:ℝ) / D| ≤ 2^39) : Exact c D q := by
  have hq := hint_close hD h hr
  obtain ⟨hl, hu⟩ := abs_le.mp hq
  obtain ⟨rl, ru⟩ := abs_le.mp hr
  have hf : fix c D ⌊q⌋ = (c / D, c % D) := by
    apply fix_eq hD
    rw [← floor_center]
    exact floor_close (lt_of_le_of_lt hq (by norm_num))
  refine ⟨hf, abs_le.mpr ⟨Int.le_floor.mpr ?_, ?_⟩, fun z ↦ ?_⟩
  · push_cast
    linarith
  · have : (⌊q⌋ : ℝ) ≤ 2^39 + 1 := (Int.floor_le q).trans (by linarith)
    exact_mod_cast this
  · rw [distance, hf]
    congr 1
    linear_combination -(Int.emod_add_mul_ediv c D)

/-! ## The three call sites of `sample_g` -/

/-- A redundant digit: `sample(0, 1, …)`. -/
theorem extra_exact {q : ℝ} (h : Hint 0 1 q) : Exact 0 1 q :=
  sample_floor Nat.one_pos h (by norm_num)

theorem extra_arg (b : ℕ) {q : ℝ} (h : Exact 0 1 q) (z : ℤ) :
    (Source.extra b).arg z = .gadget (distance 0 1 ⌊q⌋ z) 1 1 (2^gLog b) := by
  have e : distance 0 1 ⌊q⌋ z = z.natAbs := by
    rw [h.2.2]
    congr 1
    push_cast
    ring
  rw [e]
  rfl

/-- The lift: `sample(-v, q, …)`. -/
theorem lift_exact (v : ZMod 2013265921) {q : ℝ}
    (h : Hint (-(v.val:ℤ)) 2013265921 q) : Exact (-(v.val:ℤ)) 2013265921 q := by
  refine sample_floor (by norm_num) h ?_
  have hv : (v.val:ℝ) < 2013265921 := by exact_mod_cast v.val_lt
  push_cast
  rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by norm_num),
    div_le_iff₀ (by norm_num)]
  linarith

theorem lift_arg {b n : ℕ} (pr : Radix 2013265921 b n (Profile.G b) 0) (v : ZMod 2013265921)
    {q : ℝ} (h : Exact (-(v.val:ℤ)) 2013265921 q) (z : ℤ) :
    (Source.lift pr v).arg z =
      .gadget (distance (-(v.val:ℤ)) 2013265921 ⌊q⌋ z) (normAt b n) 1 (2^gLog b) := by
  have e : distance (-(v.val:ℤ)) 2013265921 ⌊q⌋ z = (Radix.liftTarget v z).natAbs := by
    rw [h.2.2, Radix.liftTarget]
    congr 1
    ring
  rw [e]
  rfl

/-- A reachable digit center is at most `32 G ≤ 2^39` in absolute value. -/
theorem digit_ratio (b i : ℕ) (x : ℤ)
    (hx : |(x:ℝ)| ≤ 32 * Profile.G b * Real.sqrt (Digits.norm b (i+1))) :
    |((x * (b:ℤ)^(i+1) : ℤ) : ℝ) / (normAt b (i+1) : ℕ)| ≤ 2^39 := by
  have hn := Digits.norm_pos b (i+1)
  have hs := Real.sqrt_pos.mpr hn
  have hsq := Real.sq_sqrt hn.le
  have hB : (b:ℝ)^(i+1) ≤ Real.sqrt (Digits.norm b (i+1)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (Digits.norm_ge b (i+1)))
  have hg := G_le b
  have hG : 0 < Profile.G b := by unfold Profile.G; positivity
  have hB0 : (0:ℝ) ≤ (b:ℝ)^(i+1) := by positivity
  rw [normAt_eq]
  push_cast
  rw [abs_div, abs_mul, abs_of_pos hn, abs_of_nonneg hB0, div_le_iff₀ hn]
  have h1 := mul_le_mul hx hB hB0 (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hg (sq_nonneg (Real.sqrt (Digits.norm b (i+1))))
  linarith

/-- A digit: `sample(h * weight, norm, …)`. -/
theorem digit_exact (b i : ℕ) (x : ℤ) {q : ℝ}
    (hx : |(x:ℝ)| ≤ 32 * Profile.G b * Real.sqrt (Digits.norm b (i+1)))
    (h : Hint (x * (b:ℤ)^(i+1)) (normAt b (i+1)) q) :
    Exact (x * (b:ℤ)^(i+1)) (normAt b (i+1)) q :=
  sample_floor (normAt_pos b (i+1)) h (digit_ratio b i x hx)

theorem digit_arg (b i : ℕ) (x : ℤ) (hb : 2 ≤ b) (hi : b^(i+1) < 2013265921) {q : ℝ}
    (h : Exact (x * (b:ℤ)^(i+1)) (normAt b (i+1)) q) (z : ℤ) :
    (Source.digit b i x hb hi).arg z =
      .gadget (distance (x * (b:ℤ)^(i+1)) (normAt b (i+1)) ⌊q⌋ z)
        (normAt b (i+1)) (normAt b i) (2^gLog b) := by
  rw [h.2.2]
  rfl

/-- The digit operands fit `i128` and `uint64_t` while the weight is below the modulus. -/
theorem digit_widths {b : ℕ} (hb : 2 ≤ b) (i : ℕ) (x : ℤ) (hw : b^(i+1) < 2013265921)
    (hx : |(x:ℝ)| ≤ 32 * Profile.G b * Real.sqrt (Digits.norm b (i+1))) :
    normAt b (i+1) < 2^63 ∧ |x * (b:ℤ)^(i+1)| < 2^102 := by
  have hn := Digits.norm_pos b (i+1)
  have hB0 : (0:ℝ) < (b:ℝ)^(i+1) := by positivity
  have hB : (b:ℝ)^(i+1) < 2^31 := by
    have : ((b^(i+1) : ℕ) : ℝ) < 2013265921 := by exact_mod_cast hw
    push_cast at this
    linarith
  have ht := norm_le_twice hb (i+1)
  have hBB : ((b:ℝ)^(i+1))^2 < 2^62 := by nlinarith
  have hs : Real.sqrt (Digits.norm b (i+1)) ≤ 2 * (b:ℝ)^(i+1) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hg := G_le b
  have hG : 0 < Profile.G b := by unfold Profile.G; positivity
  constructor
  · exact normAt_lt hb hw
  · have h1 : |(x:ℝ)| ≤ 2^40 * (b:ℝ)^(i+1) := by
      have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 32 * Profile.G b)
      nlinarith
    have : |((x * (b:ℤ)^(i+1) : ℤ) : ℝ)| < 2^102 := by
      push_cast
      rw [abs_mul, abs_of_pos hB0]
      nlinarith
    exact_mod_cast this

end SigabaNeo.Lattices.GPU.Trapdoor.Geometric

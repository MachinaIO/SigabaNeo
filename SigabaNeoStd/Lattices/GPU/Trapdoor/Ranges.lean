import SigabaNeoStd.Lattices.Trapdoor.MP12.Radix

/-!
# Integer ranges of the lifted target and the gadget digits

The scalar samplers in `cuda/gaussian.cuh` only return integers within
sixteen widths of their centre. Under that cutoff the lifted target stays
below `32 G √norm`, every digit stays below `64 G`, and the remainder handed
to the next digit satisfies the same bound one level down.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Geometric

open SigabaNeo.Lattices.Trapdoor.MP12

/-- One digit step over the reals, with `s = √norm i`, `s' = √norm (i+1)` and `B = b^(i+1)`. -/
private theorem real_step {G s s' B x j : ℝ} (hg : 0 < G) (hs : 0 < s) (hs' : 0 < s')
    (hB : 0 < B) (e1 : s'^2 = s^2 + B^2) (e2 : 3 * s^2 ≤ B^2)
    (hx : |x| ≤ 32 * G * s') (hj : |j - x * B / s'^2| ≤ 16 * G * (s / s')) :
    |j| ≤ 64 * G ∧ |x - B * j| ≤ 32 * G * s := by
  have hBs : B ≤ s' := by
    by_contra h
    nlinarith
  have hsB : s ≤ 3 / 5 * B := by
    by_contra h
    nlinarith
  have hss : 2 * s + B ≤ 2 * s' := by
    by_contra h
    nlinarith
  have ht0 : 0 ≤ s / s' := (div_pos hs hs').le
  have ht1 : s / s' ≤ 1 := (div_le_one hs').mpr (by nlinarith)
  have hts : s / s' * s' = s := div_mul_cancel₀ s hs'.ne'
  have hp : 0 < s'^2 := by positivity
  have hc : |x * B / s'^2| ≤ 32 * G := by
    rw [abs_div, abs_mul, abs_of_pos hB, abs_of_pos hp, div_le_iff₀ hp]
    nlinarith [abs_nonneg x, mul_le_mul_of_nonneg_right hx hB.le,
      mul_le_mul_of_nonneg_left hBs (by positivity : 0 ≤ 32 * G * s')]
  constructor
  · have h := abs_add_le (j - x * B / s'^2) (x * B / s'^2)
    rw [sub_add_cancel] at h
    nlinarith [mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 16 * G)]
  · have he : x - B * j = x * (s / s')^2 - B * (j - x * B / s'^2) := by
      have e3 : s^2 = s'^2 - B^2 := by linarith
      rw [div_pow, e3]
      field_simp
      ring
    have h1 : |x * (s / s')^2| ≤ 32 * G * s * (s / s') := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (s / s'))]
      have := mul_le_mul_of_nonneg_right hx (sq_nonneg (s / s'))
      have e : 32 * G * s' * (s / s')^2 = 32 * G * s * (s / s') := by
        field_simp
      linarith
    have h2 : |B * (j - x * B / s'^2)| ≤ B * (16 * G * (s / s')) := by
      rw [abs_mul, abs_of_pos hB]
      exact mul_le_mul_of_nonneg_left hj hB.le
    have h3 := abs_sub (x * (s / s')^2) (B * (j - x * B / s'^2))
    rw [he]
    have h4 : 16 * G * (s / s') * (2 * s + B) ≤ 16 * G * (s / s') * (2 * s') :=
      mul_le_mul_of_nonneg_left hss (by positivity)
    nlinarith

/-- The lifted target within sixteen widths of its centre. -/
theorem lift_range {q b n : ℕ} [NeZero q] {G : ℝ} (hg : 0 < G) (v : ZMod q) (j : ℤ)
    (hj : |(j:ℝ) - Radix.liftCenter v| ≤ 16 * Radix.liftWidth q b n G) :
    |(Radix.liftTarget v j : ℝ)| ≤ 32 * G * Real.sqrt (Digits.norm b n) := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hr : 0 ≤ G * Real.sqrt (Digits.norm b n) := mul_nonneg hg.le (Real.sqrt_nonneg _)
  have he : (Radix.liftTarget v j : ℝ) = (q:ℝ) * ((j:ℝ) - Radix.liftCenter v) := by
    unfold Radix.liftTarget Radix.liftCenter
    push_cast
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left hj hq.le
  have hw : (q:ℝ) * (16 * Radix.liftWidth q b n G) =
      16 * (G * Real.sqrt (Digits.norm b n)) := by
    unfold Radix.liftWidth
    field_simp
  rw [he, abs_mul, abs_of_pos hq]
  linarith

/-- A digit within sixteen widths of its centre, and the remainder it leaves. -/
theorem digit_range {b i : ℕ} {G : ℝ} (hb : 2 ≤ b) (hg : 0 < G) (x j : ℤ)
    (hx : |(x:ℝ)| ≤ 32 * G * Real.sqrt (Digits.norm b (i+1)))
    (hj : |(j:ℝ) - Digits.center b i x| ≤ 16 * Digits.width b G i) :
    |(j:ℝ)| ≤ 64 * G ∧
      |(Digits.remaining b i x j : ℝ)| ≤ 32 * G * Real.sqrt (Digits.norm b i) := by
  have hn := Digits.norm_pos b i
  have hn' := Digits.norm_pos b (i+1)
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hB : (0:ℝ) < (b:ℝ)^(i+1) := by positivity
  have e1 : Real.sqrt (Digits.norm b (i+1))^2 =
      Real.sqrt (Digits.norm b i)^2 + ((b:ℝ)^(i+1))^2 := by
    rw [Real.sq_sqrt hn'.le, Real.sq_sqrt hn.le]
    rfl
  have e2 : 3 * Real.sqrt (Digits.norm b i)^2 ≤ ((b:ℝ)^(i+1))^2 := by
    have h1 : Digits.norm b (i+1) = Digits.norm b i + ((b:ℝ)^(i+1))^2 := rfl
    have h2 := Digits.norm_succ b i
    have h4 : (4:ℝ) ≤ (b:ℝ)^2 := by nlinarith
    rw [Real.sq_sqrt hn.le]
    nlinarith [mul_le_mul_of_nonneg_right h4 hn.le]
  have hj' : |(j:ℝ) - (x:ℝ) * (b:ℝ)^(i+1) / Real.sqrt (Digits.norm b (i+1))^2| ≤
      16 * G * (Real.sqrt (Digits.norm b i) / Real.sqrt (Digits.norm b (i+1))) := by
    rw [Real.sq_sqrt hn'.le, ← Real.sqrt_div hn.le, mul_assoc]
    exact hj
  have h := real_step hg (Real.sqrt_pos.mpr hn) (Real.sqrt_pos.mpr hn') hB e1 e2 hx hj'
  refine ⟨h.1, ?_⟩
  have hr : (Digits.remaining b i x j : ℝ) = (x:ℝ) - (b:ℝ)^(i+1) * (j:ℝ) := by
    unfold Digits.remaining
    push_cast
    ring
  rw [hr]
  exact h.2

end SigabaNeo.Lattices.GPU.Trapdoor.Geometric

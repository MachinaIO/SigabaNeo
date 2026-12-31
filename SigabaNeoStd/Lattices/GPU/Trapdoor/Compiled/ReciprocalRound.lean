import SigabaNeoStd.GPU.Lachesis.Model.Approx

/-!
# Nearest-even rounding around a reciprocal in [1/2, 1)

Bound the binary32 rounding `Lachesis.Float.Fmt.round` of an arbitrary rational on each side of a
fixed rational `p / q` in `[1/2, 1)`. Every rational at most `p / q` rounds to a word at most the
correct rounding of `p / q` or to a negative word, and every rational at least `p / q` rounds to a
non-negative word at least that rounding. The two bounds pin the word of `Lachesis.Float.Rounds`
for arbitrary rational endpoints.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Reciprocal
open Lachesis Lachesis.Float

set_option maxRecDepth 8192

/-! ## Rounding a scaled quotient to an integer -/

theorem rint_le {neg : Bool} {n d t X : ℕ} (h : n * 2 ^ t < X * d) :
    Mode.rint .rn neg n d (t : ℤ) ≤ X := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  unfold Mode.rint
  simp only [Int.toNat_natCast, Int.toNat_neg_natCast, pow_zero, mul_one]
  exact le_trans (Nat.add_le_add_left (Bool.toNat_le _) _) ((Nat.div_lt_iff_lt_mul hd).2 h)

theorem rint_floor {neg : Bool} {n d t X : ℕ} (hd : 0 < d) (h : X * d ≤ n * 2 ^ t) :
    X ≤ Mode.rint .rn neg n d (t : ℤ) := by
  unfold Mode.rint
  simp only [Int.toNat_natCast, Int.toNat_neg_natCast, pow_zero, mul_one]
  exact le_trans ((Nat.le_div_iff_mul_le hd).2 h) (Nat.le_add_right _ _)

theorem rint_ge {neg : Bool} {n d t X : ℕ} (hd : 0 < d) (h : (2 * X + 1) * d < 2 * (n * 2 ^ t)) :
    X + 1 ≤ Mode.rint .rn neg n d (t : ℤ) := by
  unfold Mode.rint
  simp only [Int.toNat_natCast, Int.toNat_neg_natCast, pow_zero, mul_one]
  generalize n * 2 ^ t = N at *
  have hdm := Nat.div_add_mod N d
  have hlt := Nat.mod_lt N hd
  generalize N / d = r at *
  generalize N % d = s at *
  subst hdm
  by_cases hr : X + 1 ≤ r
  · exact le_trans hr (Nat.le_add_right _ _)
  · have h1 : d * X ≤ d * r := by
      by_contra hc
      have : d * (r + 1) ≤ d * X := Nat.mul_le_mul_left _ (by
        by_contra h'
        exact hc (Nat.mul_le_mul_left _ (by omega)))
      nlinarith
    have hrX : r = X := by
      have := Nat.le_of_mul_le_mul_left h1 hd
      omega
    subst hrX
    have h2 : d < 2 * s := by nlinarith
    have h3 : (s != 0) = true := by simpa using (show s ≠ 0 by omega)
    simp [h3, h2]

/-! ## The magnitude word -/

theorem mag_of {neg : Bool} {n d : ℕ} {E : ℤ}
    (hE : (n.log2 : ℤ) - d.log2 - (if n * 2 ^ d.log2 < d * 2 ^ n.log2 then 1 else 0) = E) :
    f32.mag .rn neg false n d 0 =
      ((max E (-126) + 126) * 2 ^ 23 + (Mode.rint .rn neg n d (23 - max E (-126)) : ℤ)).toNat := by
  subst hE
  unfold Fmt.mag
  simp only [show f32.exponentBias = 127 from by decide, show f32.fracWidth = 23 from by decide,
    Bool.false_and, Bool.false_eq_true, ite_false, add_zero,
    show (1 : ℤ) - ((127 : ℕ) : ℤ) = -126 from by norm_num]
  generalize max (_ : ℤ) _ = L
  rw [show 0 - L + ((23 : ℕ) : ℤ) = 23 - L from by omega,
    show L + ((127 : ℕ) : ℤ) - 1 = L + 126 from by omega]

/-- A positive rational at most `p / q < 1` has magnitude word at most `125 * 2^23 + X`, where `X`
exceeds `p / q * 2^24`. -/
theorem mag_le {neg : Bool} {n d p q X : ℕ} (hn : 0 < n) (hq : q * n ≤ p * d) (hpq : p < q)
    (hX : p * 2 ^ 24 < X * q) (hX1 : 2 ^ 23 ≤ X) :
    f32.mag .rn neg false n d 0 ≤ 125 * 2 ^ 23 + X := by
  have hq0 : 0 < q := by omega
  have hnd : n < d := by
    by_contra hc
    have h1 : p * d ≤ p * n := Nat.mul_le_mul_left _ (by omega)
    have h2 : p * n < q * n := Nat.mul_lt_mul_of_pos_right hpq hn
    omega
  have hd : 0 < d := by omega
  have ha1 := Nat.log2_self_le hn.ne'
  have ha2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hb1 := Nat.log2_self_le hd.ne'
  have hb2 : d < 2 ^ (d.log2 + 1) := Nat.lt_log2_self
  have hab : n.log2 ≤ d.log2 := by
    have : 2 ^ n.log2 < 2 ^ (d.log2 + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨m, hE, hF⟩ : ∃ m : ℕ,
      (n.log2 : ℤ) - d.log2 - (if n * 2 ^ d.log2 < d * 2 ^ n.log2 then 1 else 0) = -((m : ℤ) + 1) ∧
        n * 2 ^ m < d := by
    by_cases hc : n * 2 ^ d.log2 < d * 2 ^ n.log2
    · refine ⟨j, by simp only [hc, ↓reduceIte]; omega, ?_⟩
      rw [hj, pow_add, ← mul_assoc, mul_right_comm] at hc
      exact Nat.lt_of_mul_lt_mul_right hc
    · have hj0 : j ≠ 0 := by
        rintro rfl
        rw [hj, Nat.add_zero] at hc
        exact hc (Nat.mul_lt_mul_of_pos_right hnd (by positivity))
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      refine ⟨i, by simp only [hc, ↓reduceIte]; omega, ?_⟩
      have h1 : n * 2 ^ i < 2 ^ (n.log2 + 1) * 2 ^ i := Nat.mul_lt_mul_of_pos_right ha2 (by positivity)
      have h2 : 2 ^ (n.log2 + 1) * 2 ^ i = 2 ^ d.log2 := by rw [← pow_add, hj]; congr 1; omega
      omega
  rw [mag_of hE]
  generalize hL : max (-((m : ℤ) + 1)) (-126) = L
  have hL1 : -((m : ℤ) + 1) ≤ L := hL ▸ le_max_left _ _
  have hL2 : L ≤ -1 := hL ▸ max_le (by omega) (by omega)
  obtain ⟨s, hs⟩ : ∃ s : ℕ, 23 - L = ((24 + s : ℕ) : ℤ) := ⟨(-L - 1).toNat, by omega⟩
  rw [hs]
  by_cases hs0 : s = 0
  · subst hs0
    have hr : Mode.rint .rn neg n d ((24 + 0 : ℕ) : ℤ) ≤ X := by
      apply rint_le
      have h1 : q * n * 2 ^ 24 ≤ p * d * 2 ^ 24 := Nat.mul_le_mul_right _ hq
      have h2 : p * 2 ^ 24 * d < X * q * d := Nat.mul_lt_mul_of_pos_right hX hd
      have h3 : q * (n * 2 ^ (24 + 0)) < q * (X * d) := by
        simp only [Nat.add_zero]
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left h3
    norm_num at hX1 hr ⊢
    omega
  · have hsm' : s ≤ m := by omega
    have hr : Mode.rint .rn neg n d ((24 + s : ℕ) : ℤ) ≤ 2 ^ 24 := by
      apply rint_le
      have h1 : n * 2 ^ s ≤ n * 2 ^ m :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hsm')
      have h2 : n * 2 ^ (24 + s) = n * 2 ^ s * 2 ^ 24 := by
        rw [mul_assoc, ← pow_add, Nat.add_comm]
      rw [h2, mul_comm (2 ^ 24) d]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 hF) (by positivity)
    norm_num at hX1 hr ⊢
    omega

theorem word_ge_low {r Y : ℕ} (hr : Y + 1 ≤ r) :
    125 * 2 ^ 23 + (Y + 1) ≤ ((-1 + 126 : ℤ) * 2 ^ 23 + (r : ℤ)).toNat := by
  norm_num
  omega

theorem word_ge_one {r Y : ℕ} (hY1 : Y + 1 ≤ 2 ^ 24) (hr : 2 ^ 23 ≤ r) :
    125 * 2 ^ 23 + (Y + 1) ≤ ((0 + 126 : ℤ) * 2 ^ 23 + (r : ℤ)).toNat := by
  norm_num at hY1 hr ⊢
  omega

/-- A positive rational at least `p / q ≥ 1/2` has magnitude word at least `125 * 2^23 + Y + 1`,
where `Y + 1/2` is below `p / q * 2^24`. -/
theorem mag_ge {neg : Bool} {n d p q Y : ℕ} (hd : 0 < d) (hq : p * d ≤ q * n) (hpq : q ≤ 2 * p)
    (hY : (2 * Y + 1) * q < p * 2 ^ 25) (hY1 : Y + 1 ≤ 2 ^ 24) :
    125 * 2 ^ 23 + (Y + 1) ≤ f32.mag .rn neg false n d 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hY)
  have hd2 : d ≤ 2 * n := by
    have h1 : q * n ≤ 2 * p * n := Nat.mul_le_mul_right _ hpq
    have h2 : p * d ≤ p * (2 * n) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h2 hp
  have hn : 0 < n := by omega
  have ha1 := Nat.log2_self_le hn.ne'
  have ha2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hb1 := Nat.log2_self_le hd.ne'
  have hb2 : d < 2 ^ (d.log2 + 1) := Nat.lt_log2_self
  have hab : d.log2 ≤ n.log2 + 1 := by
    have : 2 ^ d.log2 < 2 ^ (n.log2 + 2) := by rw [pow_succ] ; omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  obtain ⟨E, hE, hE1, hE0⟩ : ∃ E : ℤ,
      (n.log2 : ℤ) - d.log2 - (if n * 2 ^ d.log2 < d * 2 ^ n.log2 then 1 else 0) = E ∧
        -1 ≤ E ∧ (E = 0 → d ≤ n) := by
    refine ⟨_, rfl, ?_, ?_⟩
    · by_cases hc : n * 2 ^ d.log2 < d * 2 ^ n.log2
      · simp only [hc, ↓reduceIte]
        have : d.log2 ≠ n.log2 + 1 := by
          intro h
          rw [h, pow_succ] at hc
          nlinarith [Nat.two_pow_pos n.log2]
        omega
      · simp only [hc, ↓reduceIte]; omega
    · by_cases hc : n * 2 ^ d.log2 < d * 2 ^ n.log2
      · simp only [hc, ↓reduceIte]
        intro h
        have h1 : n.log2 = d.log2 + 1 := by omega
        rw [h1] at ha1
        omega
      · simp only [hc, ↓reduceIte]
        intro h
        have h1 : n.log2 = d.log2 := by omega
        rw [h1] at hc
        exact Nat.le_of_mul_le_mul_right (not_lt.1 hc) (by positivity)
  rw [mag_of hE, max_eq_left (by omega : (-126 : ℤ) ≤ E)]
  rcases (by omega : E = -1 ∨ E = 0 ∨ 1 ≤ E) with rfl | rfl | h1
  · have hr : Y + 1 ≤ Mode.rint .rn neg n d ((24 : ℕ) : ℤ) := by
      apply rint_ge hd
      have h1 : (2 * Y + 1) * q * d < p * 2 ^ 25 * d := Nat.mul_lt_mul_of_pos_right hY hd
      have h2 : p * d * 2 ^ 25 ≤ q * n * 2 ^ 25 := Nat.mul_le_mul_right _ hq
      have h3 : q * ((2 * Y + 1) * d) < q * (2 * (n * 2 ^ 24)) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left h3
    rw [show (23 - (-1) : ℤ) = ((24 : ℕ) : ℤ) from by norm_num]
    exact word_ge_low hr
  · have hr : 2 ^ 23 ≤ Mode.rint .rn neg n d ((23 : ℕ) : ℤ) :=
      rint_floor hd (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (hE0 rfl))
    rw [show (23 - 0 : ℤ) = ((23 : ℕ) : ℤ) from by norm_num]
    exact word_ge_one hY1 hr
  · norm_num at hY1 ⊢
    omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Reciprocal

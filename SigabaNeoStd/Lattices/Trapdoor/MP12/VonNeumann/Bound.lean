import SigabaNeoStd.Lattices.Trapdoor.MP12.VonNeumann.Recurrence

/-!
# The comparison chain accepts with Gaussian probability

The powers `(1 - c) ^ a` are an exact fixed point of the acceptance recurrence. The
distance to it after `j` triples is at most `1 / j!`, and the fixed point at the full
threshold is within `1 / L` of `exp (-(m / L)²)`.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.VonNeumann

open Finset

variable {L : ℕ} [NeZero L]

/-- The geometric powers are fixed by the acceptance recurrence. -/
theorem fixed_point (c : ℝ) (a : ℕ) : 1 - c * ∑ r ∈ range a, (1 - c) ^ r = (1 - c) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination ih

private theorem sum_range_choose (j a : ℕ) :
    ∑ r ∈ range a, (r.choose j : ℝ) = (a.choose (j + 1) : ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

omit [NeZero L] in
private theorem rate_nonneg (m : ℕ) : 0 ≤ ((m : ℝ) / L) ^ 2 / L := by positivity

private theorem ratio_le_one {m : ℕ} (hm : m ≤ L) : ((m : ℝ) / L) ^ 2 ≤ 1 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h : (m : ℝ) / L ≤ 1 := (div_le_one hL).mpr (Nat.cast_le.mpr hm)
  exact pow_le_one₀ (by positivity) h

private theorem rate_le_one {m : ℕ} (hm : m ≤ L) : ((m : ℝ) / L) ^ 2 / L ≤ 1 := by
  have hL : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L)
  exact (div_le_one (by linarith)).mpr ((ratio_le_one hm).trans hL)

/-- The distance to the fixed point shrinks by one summation per triple. -/
theorem abs_prob_sub_pow_le {m : ℕ} (hm : m ≤ L) (j : ℕ) {a : ℕ} (ha : a ≤ L) :
    |prob L m j a - (1 - ((m : ℝ) / L) ^ 2 / L) ^ a| ≤
      a.choose j * (((m : ℝ) / L) ^ 2 / L) ^ j := by
  have hc0 := rate_nonneg (L := L) m
  have hc1 := rate_le_one hm
  generalize hc : ((m : ℝ) / L) ^ 2 / L = c at hc0 hc1
  induction j generalizing a with
  | zero =>
    have h0 : 0 ≤ (1 - c) ^ a := pow_nonneg (by linarith) a
    have h1 : (1 - c) ^ a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [prob_zero, Nat.choose_zero_right, pow_zero, abs_le]
    constructor <;> norm_num <;> linarith
  | succ j ih =>
    have hrec : prob L m (j + 1) a - (1 - c) ^ a =
        -c * ∑ r ∈ range a, (prob L m j r - (1 - c) ^ r) := by
      rw [prob_succ hm ha, hc, ← fixed_point c a, Finset.sum_sub_distrib]
      ring
    rw [hrec, abs_mul, abs_neg, abs_of_nonneg hc0]
    calc c * |∑ r ∈ range a, (prob L m j r - (1 - c) ^ r)|
        ≤ c * ∑ r ∈ range a, |prob L m j r - (1 - c) ^ r| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc0
      _ ≤ c * ∑ r ∈ range a, ((r.choose j : ℝ) * c ^ j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr =>
            ih ((Finset.mem_range.mp hr).le.trans ha)) hc0
      _ = a.choose (j + 1) * c ^ (j + 1) := by
          rw [← Finset.sum_mul, sum_range_choose]
          ring

/-- The fixed point at the full threshold is within `1 / L` of the Gaussian weight. -/
theorem abs_pow_sub_exp_le {m : ℕ} (hm : m ≤ L) :
    |(1 - ((m : ℝ) / L) ^ 2 / L) ^ L - Real.exp (-((m : ℝ) / L) ^ 2)| ≤ 1 / (L : ℝ) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hx0 : 0 ≤ ((m : ℝ) / L) ^ 2 := by positivity
  have hx1 := ratio_le_one hm
  have hc0 := rate_nonneg (L := L) m
  have hc1 := rate_le_one hm
  have hLc : (L : ℝ) * (((m : ℝ) / L) ^ 2 / L) = ((m : ℝ) / L) ^ 2 := by field_simp
  generalize ((m : ℝ) / L) ^ 2 = x at *
  generalize hy : x / L = y at *
  have hexp : Real.exp (-y) ^ L = Real.exp (-x) := by
    rw [← Real.exp_nat_mul, ← hLc]
    ring_nf
  have hupper : (1 - y) ^ L ≤ Real.exp (-x) := by
    rw [← hexp]
    exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg y) L
  have hbase : Real.exp (-y) * (1 - y ^ 2) ≤ 1 - y := by
    have h1 : Real.exp (-y) * (1 + y) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) (Real.exp_pos (-y)).le
      rw [← Real.exp_add] at h
      simpa [add_comm] using h
    calc Real.exp (-y) * (1 - y ^ 2) = Real.exp (-y) * (1 + y) * (1 - y) := by ring
      _ ≤ 1 * (1 - y) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = 1 - y := one_mul _
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
  have hpow : (Real.exp (-y) * (1 - y ^ 2)) ^ L ≤ (1 - y) ^ L :=
    pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by linarith)) hbase L
  have hbern : 1 + (L : ℝ) * (-y ^ 2) ≤ (1 + -y ^ 2) ^ L :=
    one_add_mul_le_pow (by linarith) L
  have hLy : (L : ℝ) * y ^ 2 ≤ 1 / (L : ℝ) := by
    have : (L : ℝ) * y ^ 2 = x * x / L := by
      rw [← hy]
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by nlinarith) hL.le
  have hle1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  have hlower : Real.exp (-x) - 1 / (L : ℝ) ≤ (1 - y) ^ L := by
    rw [mul_pow, hexp] at hpow
    have h2 : Real.exp (-x) * (1 + (L : ℝ) * (-y ^ 2)) ≤ Real.exp (-x) * (1 - y ^ 2) ^ L := by
      have := mul_le_mul_of_nonneg_left hbern hpos.le
      simpa [sub_eq_add_neg] using this
    nlinarith [mul_nonneg hpos.le (mul_nonneg hL.le (sq_nonneg y)),
      mul_le_mul_of_nonneg_right hle1 (mul_nonneg hL.le (sq_nonneg y))]
  rw [abs_le]
  constructor <;> linarith [div_pos one_pos hL]

/-- After `j` triples at the full threshold the chain accepts with Gaussian probability,
up to `1 / j! + 1 / L`. -/
theorem abs_prob_sub_exp_le {m : ℕ} (hm : m ≤ L) (j : ℕ) :
    |prob L m j L - Real.exp (-((m : ℝ) / L) ^ 2)| ≤ 1 / (j.factorial : ℝ) + 1 / (L : ℝ) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 := abs_prob_sub_pow_le hm j (le_refl L)
  have h2 := abs_pow_sub_exp_le hm
  have hx0 : 0 ≤ ((m : ℝ) / L) ^ 2 := by positivity
  have hx1 := ratio_le_one hm
  have hfac : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
  have h3 : (L.choose j : ℝ) * (((m : ℝ) / L) ^ 2 / L) ^ j ≤ 1 / (j.factorial : ℝ) := by
    calc (L.choose j : ℝ) * (((m : ℝ) / L) ^ 2 / L) ^ j
        ≤ ((L : ℝ) ^ j / j.factorial) * (((m : ℝ) / L) ^ 2 / L) ^ j :=
          mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j L) (by positivity)
      _ = (((m : ℝ) / L) ^ 2) ^ j / j.factorial := by
          rw [div_pow (((m : ℝ) / L) ^ 2)]
          field_simp
      _ ≤ 1 / (j.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_one₀ hx0 hx1) hfac.le
  have habs := abs_sub_le (prob L m j L) ((1 - ((m : ℝ) / L) ^ 2 / L) ^ L)
    (Real.exp (-((m : ℝ) / L) ^ 2))
  linarith

/-- The honest finite sampler: `4 * X` triples of `2 * X`-bit coordinates accept with
probability within `8 / 2 ^ (2 * X)` of the Gaussian weight. -/
theorem abs_map_run_triples_sub_exp_le (X : ℕ) (hX : 224 ≤ X) (m : ℕ)
    (hm : m < 2 ^ (2 * X)) :
    |(((triples (2 ^ (2 * X)) (4 * X)).map (run m (2 ^ (2 * X)))) true).toReal -
        Real.exp (-((m : ℝ) / (2 ^ (2 * X) : ℕ)) ^ 2)| ≤ 8 / (2 : ℝ) ^ (2 * X) := by
  have _ := hX
  have h := abs_prob_sub_exp_le (L := 2 ^ (2 * X)) hm.le (4 * X)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * X) := by positivity
  have hfac : ((2 : ℝ) ^ (2 * X)) ≤ ((4 * X).factorial : ℝ) := by
    have h1 := Nat.two_pow_mul_factorial_le_factorial_two_mul (2 * X)
    have h2 : 2 ^ (2 * X) ≤ (4 * X).factorial := by
      rw [show 4 * X = 2 * (2 * X) by ring]
      exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans h1
    exact_mod_cast h2
  have h3 : 1 / ((4 * X).factorial : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * X) :=
    one_div_le_one_div_of_le hpos hfac
  have hcast : ((2 ^ (2 * X) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * X) := by push_cast; rfl
  unfold prob at h
  rw [hcast] at h ⊢
  calc _ ≤ 1 / ((4 * X).factorial : ℝ) + 1 / (2 : ℝ) ^ (2 * X) := h
    _ ≤ 8 / (2 : ℝ) ^ (2 * X) := by
      have h4 : 1 / (2 : ℝ) ^ (2 * X) + 1 / (2 : ℝ) ^ (2 * X) ≤ 8 / (2 : ℝ) ^ (2 * X) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hpos.le
      linarith

end SigabaNeo.Lattices.Trapdoor.MP12.VonNeumann

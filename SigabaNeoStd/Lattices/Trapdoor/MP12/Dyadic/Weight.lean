import SigabaNeoStd.Lattices.Trapdoor.MP12.Dyadic.Retry

/-!
# The weight of one proposal

A proposal returns each integer of the range with the probability of X
successful tests at its high bits. This is within `10*X/L` of the Gaussian
weight, from the test error and from the discarded low bits.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

open scoped ENNReal
open Cslib.Probability
noncomputable section

variable {X : ℕ} {test : ℕ → PMF Bool}

theorem allTests_true (test : ℕ → PMF Bool) (v k : ℕ) :
    allTests test v k true = test v true ^ k := by
  induction k with
  | zero => simp [allTests]
  | succ k ih =>
    rw [allTests, PMF.bind_apply, tsum_bool]
    simp [PMF.pure_apply, ih, pow_succ']

theorem point_injective {s t : Bool} {m n : ℕ} (h : point s m = point t n) : s = t ∧ m = n := by
  unfold point at h
  cases s <;> cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;>
    first | (exfalso; omega) | exact ⟨rfl, by omega⟩

/-- The outputs of a proposal. -/
def range (X : ℕ) : Finset ℤ := Finset.Ico (-(W X : ℤ)) (W X)

theorem point_mem (sign : Bool) (m : Fin (W X)) : point sign m ∈ range X := by
  have := m.2
  unfold point range
  rw [Finset.mem_Ico]
  split_ifs <;> omega

theorem exists_point {z : ℤ} (h : z ∈ range X) : ∃ sign, ∃ m : Fin (W X), z = point sign m := by
  rw [range, Finset.mem_Ico] at h
  by_cases hz : 0 ≤ z
  · exact ⟨false, ⟨z.toNat, by omega⟩, by simp [point]; omega⟩
  · exact ⟨true, ⟨(-1 - z).toNat, by omega⟩, by simp [point]; omega⟩

theorem attempt_some (X : ℕ) (test : ℕ → PMF Bool) (z : ℤ) : attempt X test (some z) =
    ∑ sign : Bool, ∑ m : Fin (W X), (2 * (W X : ℝ≥0∞))⁻¹ *
      if z = point sign m then test (high X m) true ^ X else 0 := by
  rw [attempt, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun sign _ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PMF.bind_apply, tsum_bool, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), allTests_true]
  simp [PMF.pure_apply, mul_assoc]

theorem attempt_point (X : ℕ) (test : ℕ → PMF Bool) (sign : Bool) (m : Fin (W X)) :
    attempt X test (some (point sign m)) * (2 * (W X : ℝ≥0∞)) = test (high X m) true ^ X := by
  rw [attempt_some, Finset.sum_eq_single sign, Finset.sum_eq_single m]
  · simp only [ite_true]
    rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel, one_mul]
    · exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (W_pos X).ne')
    · exact ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
  · intro n _ hn
    have hne : ¬ point sign m = point sign n := fun h ↦ hn (Fin.ext (point_injective h).2.symm)
    simp [hne]
  · simp
  · intro s _ hs
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hne : ¬ point sign m = point s n := fun h ↦ hs (point_injective h).1.symm
    simp [hne]
  · simp

theorem attempt_outside {z : ℤ} (h : z ∉ range X) : attempt X test (some z) = 0 := by
  rw [attempt_some]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  have hne : ¬ z = point s m := fun e ↦ h (by rw [e]; exact point_mem s m)
  simp [hne]

/-- The Gaussian weight in the normalization of the proposal. -/
def gauss (X : ℕ) (z : ℤ) : ℝ := Real.exp (-(X : ℝ) * ((z : ℝ) / (W X : ℝ))^2)

theorem rho_width (hX : 1 ≤ X) (z : ℤ) :
    rho (((z : ℝ) - 0)^2 / width X ^ 2) = ENNReal.ofReal (gauss X z) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hw : (0 : ℝ) < W X := by exact_mod_cast W_pos X
  rw [sub_zero, rho, gauss, width, mul_pow, Real.sq_sqrt (by positivity)]
  congr 2
  field_simp

private theorem pow_close {p e : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (k : ℕ) : |p^k - e^k| ≤ k * |p - e| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : p^(k+1) - e^(k+1) = p * (p^k - e^k) + (p - e) * e^k := by ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (pow_nonneg he0 k)]
    have h1 : p * |p^k - e^k| ≤ 1 * (k * |p - e|) :=
      mul_le_mul hp1 ih (abs_nonneg _) zero_le_one
    have h2 : |p - e| * e^k ≤ |p - e| * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ he0 he1) (abs_nonneg _)
    push_cast
    linarith

private theorem step {a b l p : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ a + l) (hb1 : b ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : |p - Real.exp (-a^2)| ≤ 8*l) :
    |p^X - Real.exp (-(X : ℝ) * b^2)| ≤ 10 * X * l := by
  have hx : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hl : 0 ≤ l := by linarith
  have h1 := pow_close hp0 hp1 (Real.exp_pos (-a^2)).le
    (Real.exp_le_one_iff.2 (by nlinarith)) X
  rw [← Real.exp_nat_mul] at h1
  have hd : 0 ≤ b^2 - a^2 := by nlinarith
  have hd2 : b^2 - a^2 ≤ 2*l := by nlinarith
  have e : Real.exp (-(X : ℝ) * b^2) =
      Real.exp ((X : ℝ) * -a^2) * Real.exp (-((X : ℝ) * (b^2 - a^2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE0 := (Real.exp_pos ((X : ℝ) * -a^2)).le
  have hE1 : Real.exp ((X : ℝ) * -a^2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have ht := Real.add_one_le_exp (-((X : ℝ) * (b^2 - a^2)))
  have ht1 : Real.exp (-((X : ℝ) * (b^2 - a^2))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hx hd])
  have hm : (X : ℝ) * (b^2 - a^2) ≤ X * (2*l) := mul_le_mul_of_nonneg_left hd2 hx
  have hk : (X : ℝ) * |p - Real.exp (-a^2)| ≤ X * (8*l) := mul_le_mul_of_nonneg_left hp hx
  have hlow : Real.exp ((X : ℝ) * -a^2) * (1 - Real.exp (-((X : ℝ) * (b^2 - a^2)))) ≤
      1 * ((X : ℝ) * (b^2 - a^2)) :=
    mul_le_mul hE1 (by linarith) (by linarith) zero_le_one
  have hup : 0 ≤ Real.exp ((X : ℝ) * -a^2) * (1 - Real.exp (-((X : ℝ) * (b^2 - a^2)))) :=
    mul_nonneg hE0 (by linarith)
  rw [e]
  have h1' := abs_le.1 (h1.trans hk)
  rw [abs_le]
  constructor <;> nlinarith [h1'.1, h1'.2]

/-- The acceptance weight is within `10*X/L` of the Gaussian weight. -/
theorem weight_close (hacc : Accurate X test) (sign : Bool) (m : Fin (W X)) :
    |(test (high X m) true).toReal ^ X - gauss X (point sign m)| ≤ 10 * X / (L X : ℝ) := by
  have hL : (0 : ℝ) < L X := by exact_mod_cast L_pos X
  have hW : (0 : ℝ) < W X := by exact_mod_cast W_pos X
  have hQ : 0 < 2^(X*X) := Nat.pow_pos (by norm_num)
  have hv1 : high X m * 2^(X*X) ≤ m := Nat.div_mul_le_self _ _
  have hv2 : (m : ℕ) < (high X m + 1) * 2^(X*X) := by
    rw [high, mul_comm]
    exact Nat.lt_mul_div_succ _ hQ
  obtain ⟨y, hy, hy1, hy2, hy3⟩ : ∃ y : ℕ, ((point sign m : ℤ) : ℝ)^2 = (y : ℝ)^2 ∧
      high X m * 2^(X*X) ≤ y ∧ y ≤ (high X m + 1) * 2^(X*X) ∧ y ≤ W X := by
    have := m.2
    cases sign
    · exact ⟨m, by simp [point], hv1, hv2.le, by omega⟩
    · refine ⟨m + 1, ?_, by omega, hv2, by omega⟩
      simp only [point, ite_true]
      push_cast
      ring
  have hWe : (W X : ℝ) = (2^(X*X) : ℕ) * L X := by exact_mod_cast W_eq X
  have hq : (0 : ℝ) < (2^(X*X) : ℕ) := by exact_mod_cast hQ
  have r1 : (high X m : ℝ) * (2^(X*X) : ℕ) ≤ y := by exact_mod_cast hy1
  have r2 : (y : ℝ) ≤ (high X m + 1) * (2^(X*X) : ℕ) := by exact_mod_cast hy2
  have r3 : (y : ℝ) ≤ W X := by exact_mod_cast hy3
  have hs := step (X := X) (a := (high X m : ℝ) / L X) (b := (y : ℝ) / W X) (l := 1 / (L X : ℝ))
    (p := (test (high X m) true).toReal) (by positivity)
    (by rw [div_le_div_iff₀ hL hW, hWe]; nlinarith)
    (by rw [← add_div, div_le_div_iff₀ hW hL, hWe]; nlinarith)
    ((div_le_one hW).2 r3) ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
    (by
      have h := hacc _ (high_lt m.2)
      have hc : (L X : ℝ) = (2 : ℝ)^(2*X) := by simp [L]
      rw [← hc] at h
      rw [mul_one_div]
      exact h)
  rw [mul_one_div] at hs
  rw [gauss, div_pow, hy, ← div_pow]
  exact hs

end
end SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

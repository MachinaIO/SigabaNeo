import SigabaNeoStd.Lattices.Trapdoor.MP12.Flat

/-!
# Uniform bounds for translates of a correlated discrete Gaussian

Complete the square in one coordinate at a time. Every Schur complement
inherits the same bound on precision by testing the eliminated coordinate
at zero. This avoids computing an inverse or a determinant in the sampler.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

variable {ℓ : ℕ}

abbrev RV (n : ℕ) := Fin n → ℝ
abbrev ZV (n : ℕ) := Fin n → ℤ

variable {n : ℕ}

def sq (x : RV n) : ℝ := ∑ i, (x i)^2

theorem sq_nonneg' (x : RV n) : 0 ≤ sq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sq_pos' {x : RV n} (h : x ≠ 0) : 0 < sq x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

def realV (v : ZV n) : RV n := fun i ↦ v i

def mass (Q : QuadraticForm ℝ (RV n)) (c : RV n) :=
  ∑' z : ZV n, rho (Q (realV z - c))

theorem Band.sum {α : Type} {k : ℕ} {a b : α → ℝ≥0∞} (h : ∀ i, Band ℓ k (a i) (b i)) :
    Band ℓ k (∑' i, a i) (∑' i, b i) := by
  unfold Band
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  exact ⟨tsum_le_tsum fun i ↦ (h i).1, tsum_le_tsum fun i ↦ (h i).2⟩

theorem Band.scale {k : ℕ} {c x : ℝ≥0∞} (h : Band ℓ k c x) (a : ℝ≥0∞) :
    Band ℓ k (a*c) (a*x) := by
  unfold Band
  rw [mul_assoc, mul_assoc]
  exact ⟨mul_le_mul' le_rfl h.1, mul_le_mul' le_rfl h.2⟩

theorem Band.trans {k l : ℕ} {c b a : ℝ≥0∞} (h : Band ℓ k c b) (g : Band ℓ l b a) :
    Band ℓ (k+l) c a := by
  unfold Band
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact ⟨(mul_le_mul' h.1 le_rfl).trans g.1, g.2.trans (mul_le_mul' h.2 le_rfl)⟩

namespace Eliminate

private def cons (f : RV n →ₗ[ℝ] ℝ) : RV n →ₗ[ℝ] RV (n+1) where
  toFun x := Fin.cons (f x) x
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' c x := by ext i; cases i using Fin.cases <;> simp

private def axis (n : ℕ) : RV (n+1) := Fin.cons 1 0

private theorem sq_cons (x : ℝ) (v : RV n) : sq (Fin.cons x v) = x^2 + sq v := by
  simp [sq, Fin.sum_univ_succ]

private theorem axis_ne (n : ℕ) : axis n ≠ 0 := by
  intro he
  simpa [axis] using congrFun he 0

variable (Q : QuadraticForm ℝ (RV (n+1)))

private def slope : RV n →ₗ[ℝ] ℝ :=
  (-(1 / (2 * Q (axis n)))) • (Q.polarBilin (axis n)).comp (cons 0)

private def residual : QuadraticForm ℝ (RV n) := Q.comp (cons (slope Q))

private theorem expand (t : ℝ) (x : RV n) :
    Q (Fin.cons t x) = t*t*Q (axis n) + Q (cons 0 x) +
      t * QuadraticMap.polar Q (axis n) (cons 0 x) := by
  have e : (Fin.cons t x : RV (n+1)) = t • axis n + cons 0 x := by
    funext i
    cases i using Fin.cases <;> simp [axis, cons]
  rw [e, QuadraticMap.map_add Q, Q.map_smul, Q.polar_smul_left, smul_eq_mul, smul_eq_mul]

private theorem complete (ha : 0 < Q (axis n)) (t : ℝ) (x : RV n) :
    Q (Fin.cons t x) = residual Q x + Q (axis n) * (t - slope Q x)^2 := by
  change Q (Fin.cons t x) = Q (Fin.cons (slope Q x) x) + _
  rw [expand, expand Q (slope Q x)]
  simp only [slope, LinearMap.smul_apply, LinearMap.comp_apply,
    QuadraticMap.polarBilin_apply_apply, smul_eq_mul]
  field_simp
  ring

private theorem residual_pos (hp : ∀ x, x ≠ 0 → 0 < Q x) (x : RV n) (hx : x ≠ 0) :
    0 < residual Q x := by
  apply hp
  intro he
  apply hx
  funext i
  simpa [cons] using congrFun he i.succ

private theorem residual_le (ha : 0 < Q (axis n)) (hu : ∀ x, floorWidth ℓ ^ 2 * Q x ≤ sq x) (x : RV n) :
    floorWidth ℓ ^ 2 * residual Q x ≤ sq x := by
  have h := hu (Fin.cons 0 x)
  rw [complete Q ha, sq_cons] at h
  linarith [mul_nonneg (sq_nonneg (floorWidth ℓ)) (mul_nonneg ha.le (sq_nonneg (0 - slope Q x)))]

private theorem step (hp : ∀ x, x ≠ 0 → 0 < Q x) (hu : ∀ x, floorWidth ℓ ^ 2 * Q x ≤ sq x)
    (c : RV (n+1)) :
    Band ℓ 1 (ENNReal.ofReal (Real.sqrt (Q (axis n))⁻¹) * mass (residual Q) (Fin.tail c))
      (mass Q c) := by
  let s := Real.sqrt (Q (axis n))⁻¹
  have ha := hp _ (axis_ne n)
  have hq : floorWidth ℓ ^ 2 * Q (axis n) ≤ 1 := by
    simpa [axis, sq_cons, sq, Fin.sum_univ_succ] using hu (axis n)
  have hs : floorWidth ℓ ≤ s := by
    have hs2 : s^2 = (Q (axis n))⁻¹ := Real.sq_sqrt (by positivity)
    have h49 : floorWidth ℓ ^ 2 ≤ s^2 := by rw [hs2, ← one_div, le_div_iff₀ ha]; exact hq
    nlinarith [Real.sqrt_nonneg (Q (axis n))⁻¹]
  let d : RV n := Fin.tail c
  let p (z : ZV n) := rho (residual Q (realV z - d))
  let b (z : ZV n) := c 0 + slope Q (realV z-d)
  have e : mass Q c = ∑' z : ZV n, p z * scalarMass s (b z) := by
    unfold mass
    rw [← (Fin.consEquiv fun _ : Fin (n+1) ↦ ℤ).tsum_eq, tsum_prod', tsum_comm]
    refine tsum_congr fun z ↦ ?_
    rw [scalarMass, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have he : (realV ((Fin.consEquiv fun _ : Fin (n+1) ↦ ℤ) (j,z)) - c) =
        Fin.cons ((j : ℝ) - c 0) (realV z - d) := by
      funext i
      cases i using Fin.cases <;> simp [realV, d, Fin.consEquiv, Fin.tail]
    rw [he, complete Q ha, rho_add, show s^2 = (Q (axis n))⁻¹ from
      Real.sq_sqrt (by positivity), div_inv_eq_mul]
    unfold b p
    congr 2
    ring
  rw [e, mul_comm, mass, ← ENNReal.tsum_mul_right]
  exact Band.sum fun z ↦ (scalar_band hs (b z)).scale (p z)

end Eliminate

open Eliminate in
/-- A normalizer independent of the shift. The precision bound holds for every
scalar pivot produced by eliminating one coordinate at a time. -/
theorem mass_band (Q : QuadraticForm ℝ (RV n))
    (hp : ∀ x, x ≠ 0 → 0 < Q x) (hu : ∀ x, floorWidth ℓ ^ 2 * Q x ≤ sq x) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ v, Band ℓ n c (mass Q v) := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, ENNReal.one_lt_top, fun v ↦ ?_⟩
    have h (x : ZV 0) : realV x - v = 0 := Subsingleton.elim _ _
    simp only [mass, h, QuadraticMap.map_zero, rho_zero, Band, pow_zero, one_mul]
    simp
  | succ n ih =>
    obtain ⟨c, hc, ht, hb⟩ := ih (residual Q) (residual_pos Q hp)
      (residual_le Q (hp _ (axis_ne _)) hu)
    have hs : 0 < Real.sqrt (Q (axis n))⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr (hp _ (axis_ne _)))
    refine ⟨ENNReal.ofReal (Real.sqrt (Q (axis n))⁻¹) * c,
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hs).ne' hc.ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht,
      fun v ↦ ?_⟩
    exact ((hb (Fin.tail v)).scale _).trans (step Q hp hu v)

namespace Eliminate

variable (Q : QuadraticForm ℝ (RV (n+1)))

/-- A Schur complement does not increase the form on the remaining coordinates. -/
private theorem residual_le_tail (ha : 0 < Q (axis n)) (x : RV n) :
    residual Q x ≤ Q (Fin.cons 0 x) := by
  rw [complete Q ha]
  linarith [mul_nonneg ha.le (sq_nonneg (0 - slope Q x))]

/-- The lower half of `step`, from a bound on the eliminated pivot alone. -/
private theorem step_lower (hp : ∀ x, x ≠ 0 → 0 < Q x)
    (hq : floorWidth ℓ ^ 2 * Q (axis n) ≤ 1) (c : RV (n+1)) :
    ENNReal.ofReal (Real.sqrt (Q (axis n))⁻¹) * mass (residual Q) (Fin.tail c) * lower ℓ ≤
      mass Q c := by
  let s := Real.sqrt (Q (axis n))⁻¹
  have ha := hp _ (axis_ne n)
  have hs : floorWidth ℓ ≤ s := by
    have hs2 : s^2 = (Q (axis n))⁻¹ := Real.sq_sqrt (by positivity)
    have h49 : floorWidth ℓ ^ 2 ≤ s^2 := by rw [hs2, ← one_div, le_div_iff₀ ha]; exact hq
    nlinarith [Real.sqrt_nonneg (Q (axis n))⁻¹]
  let d : RV n := Fin.tail c
  let p (z : ZV n) := rho (residual Q (realV z - d))
  let b (z : ZV n) := c 0 + slope Q (realV z-d)
  have e : mass Q c = ∑' z : ZV n, p z * scalarMass s (b z) := by
    unfold mass
    rw [← (Fin.consEquiv fun _ : Fin (n+1) ↦ ℤ).tsum_eq, tsum_prod', tsum_comm]
    refine tsum_congr fun z ↦ ?_
    rw [scalarMass, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have he : (realV ((Fin.consEquiv fun _ : Fin (n+1) ↦ ℤ) (j,z)) - c) =
        Fin.cons ((j : ℝ) - c 0) (realV z - d) := by
      funext i
      cases i using Fin.cases <;> simp [realV, d, Fin.consEquiv, Fin.tail]
    rw [he, complete Q ha, rho_add, show s^2 = (Q (axis n))⁻¹ from
      Real.sq_sqrt (by positivity), div_inv_eq_mul]
    unfold b p
    congr 2
    ring
  have hb := (Band.sum fun z ↦ (scalar_band hs (b z)).scale (p z)).1
  rw [ENNReal.tsum_mul_right, pow_one] at hb
  rw [e, mul_comm (ENNReal.ofReal _)]
  exact hb

end Eliminate

open Eliminate in
/-- A lower bound on every translate from the diagonal alone. Eliminating a
coordinate does not increase the remaining diagonal entries, so each scalar
pivot is at most the corresponding diagonal entry of the original form. -/
theorem mass_lower (Q : QuadraticForm ℝ (RV n)) (hp : ∀ x, x ≠ 0 → 0 < Q x)
    (w : Fin n → ℝ) (hw : ∀ i, floorWidth ℓ ≤ w i)
    (hq : ∀ i, w i ^ 2 * Q (Pi.single i 1) ≤ 1) (c : RV n) :
    (∏ i, ENNReal.ofReal (w i)) * lower ℓ ^ n ≤ mass Q c := by
  induction n with
  | zero =>
    have h (x : ZV 0) : realV x - c = 0 := Subsingleton.elim _ _
    simp only [mass, h, QuadraticMap.map_zero, rho_zero, pow_zero, mul_one]
    simp
  | succ n ih =>
    have ha := hp _ (axis_ne n)
    have hax : axis n = Pi.single 0 1 := by
      funext i
      cases i using Fin.cases <;> simp [axis]
    have hf := floorWidth_ge ℓ
    have hq0 : w 0 ^ 2 * Q (axis n) ≤ 1 := hax ▸ hq 0
    have hfl : floorWidth ℓ ^ 2 * Q (axis n) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (hw 0) 2) ha.le).trans hq0
    have hsq : w 0 ≤ Real.sqrt (Q (axis n))⁻¹ := by
      apply Real.le_sqrt_of_sq_le
      rw [← one_div, le_div_iff₀ ha]
      exact hq0
    have hr := ih (residual Q) (residual_pos Q hp) (fun i ↦ w i.succ) (fun i ↦ hw i.succ)
      (fun i ↦ by
        have h1 := residual_le_tail Q ha (Pi.single i 1)
        have h2 : (Fin.cons 0 (Pi.single i 1) : RV (n+1)) = Pi.single i.succ 1 := by
          funext j
          cases j using Fin.cases <;> simp [Pi.single_apply, Fin.succ_ne_zero, eq_comm]
        rw [h2] at h1
        exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (hq i.succ))
      (Fin.tail c)
    rw [Fin.prod_univ_succ, pow_succ]
    refine le_trans ?_ (step_lower Q hp hfl c)
    rw [mul_assoc (ENNReal.ofReal (w 0)), ← mul_assoc _ (lower ℓ ^ n), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hsq) hr) le_rfl

end
end SigabaNeo.Lattices.Trapdoor.MP12

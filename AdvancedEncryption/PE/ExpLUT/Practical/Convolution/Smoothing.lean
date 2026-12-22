import PE.ExpLUT.Practical.LimbMass

/-! Uniform comparison of shifted Gaussian sums on any finite integer product.
We move one center coordinate at a time. With all other integer coordinates fixed,
the two slices have the same constant after completing the square. -/
namespace AdvancedEncryption.ExpLUT.Practical.Convolution
open Matrix CenterError SigabaNeo.Lattices ZLattice
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι]

def realVec (x : ι → ℤ) : ι → ℝ := fun i => x i

def kernel (a : ℝ) := ENNReal.ofReal (Real.exp (-a / 2))

theorem kernel_add (a b : ℝ) : kernel (a+b) = kernel a * kernel b := by
  rw [kernel, kernel, kernel, neg_add, add_div, Real.exp_add, ENNReal.ofReal_mul (by positivity)]

def quad (H : Matrix ι ι ℝ) (x : ι → ℝ) := x ⬝ᵥ H *ᵥ x

def theta (H : Matrix ι ι ℝ) (a : ι → ℝ) :=
  ∑' x : ι → ℤ, kernel (quad H (realVec x - a))

/-- In the exponent -xᵀHx/2 the diagonal coefficient is at most π/64. -/
def Wide (H : Matrix ι ι ℝ) : Prop := ∀ i, 0 < H i i ∧ H i i ≤ Real.pi / 32

def drift := ENNReal.ofReal (1 + 1/2^158)

/-- This version compares arbitrary real centers with no discretization. -/
theorem scalar_sum {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (∑' z : ℤ, LimbMass.rho s (z-a)) = ENNReal.ofReal (gaussianMass (perp B0) s (pt a)) := by
  let m := gaussianMass (perp B0) s (pt a)
  have hm : 0 < m := gaussianMass_pos _ _ hs _
  have e (z : ℤ) : LimbMass.rho s (z-a) = scalar hs a z * ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_toReal ((scalar hs a).apply_ne_top z), scalar_apply,
      ← ENNReal.ofReal_mul (by positivity)]
    unfold m at *
    rw [div_mul_cancel₀ _ hm.ne']
    rfl
  simp_rw [e]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem slice_bound {d : ℝ} (hd : 0 < d) (hu : d ≤ Real.pi/32)
    (l c a b : ℝ) :
    (∑' z : ℤ, kernel (c + l*(z-a) + d*(z-a)^2)) ≤
      drift * ∑' z : ℤ, kernel (c + l*(z-b) + d*(z-b)^2) := by
  let s := Real.sqrt (2*Real.pi/d)
  have hp : 0 < s := by unfold s; positivity
  have hw : 8 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hd]
    linarith
  have eq (x : ℝ) (z : ℤ) : kernel (c + l*(z-x) + d*(z-x)^2) =
      kernel (c - l^2/(4*d)) * LimbMass.rho s (z-(x-l/(2*d))) := by
    unfold kernel LimbMass.rho
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
      show s^2 = 2*Real.pi/d from Real.sq_sqrt (by positivity)]
    congr 2
    field_simp
    ring
  simp_rw [eq]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, scalar_sum hp, scalar_sum hp, mul_left_comm drift]
  apply mul_le_mul_right
  rw [drift, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (gaussianMass_pos _ _ hp _)).mp
    (Smoothing.center_ratio hw _ _))

variable [DecidableEq ι]

private theorem change_one {H : Matrix ι ι ℝ} (hw : Wide H) (a b : ι → ℝ)
    (i : ι) (he : ∀ j, j ≠ i → a j = b j) : theta H a ≤ drift * theta H b := by
  let E := (Equiv.funSplitAt i ℤ).symm
  rw [theta, theta, ← E.tsum_eq, ← E.tsum_eq (fun x => kernel (quad H (realVec x - b))),
    tsum_prod', tsum_prod', tsum_comm, tsum_comm (f := fun z y =>
      kernel (quad H (realVec (E (z,y)) - b))), ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro y
  let u : ι → ℝ := Pi.single i 1
  let v : ι → ℝ := Function.update (realVec (E (0,y)) - b) i 0
  have hu : quad H u = H i i := by
    rw [quad, dotProduct_comm, dotProduct_single, mul_one]
    change (H i) ⬝ᵥ (Pi.single i 1) = _
    rw [dotProduct_single, mul_one]
  have eq (x : ι → ℝ) (hx : ∀ j, j ≠ i → x j = b j) (z : ℤ) :
      quad H (realVec (E (z,y)) - x) =
        quad H v + (v ⬝ᵥ H *ᵥ u + u ⬝ᵥ H *ᵥ v) * (z-x i) + H i i * (z-x i)^2 := by
    have ev : realVec (E (z,y)) - x = v + ((z:ℝ)-x i) • u := by
      funext j
      by_cases hj : j = i
      · subst j; simp [v, realVec, E, u, Equiv.funSplitAt]
      · simp [v, realVec, E, u, Equiv.funSplitAt, hj, hx j hj]
    rw [ev, ← hu]
    simp only [quad, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  simp_rw [eq a he, eq b (fun _ _ => rfl)]
  exact slice_bound (hw i).1 (hw i).2 _ _ _ _

/-- A uniform ratio in extended nonnegative reals. The statement needs no
positive definiteness or summability assumption. -/
theorem theta_ratio {H : Matrix ι ι ℝ} (hw : Wide H) (a b : ι → ℝ) :
    theta H a ≤ drift ^ Fintype.card ι * theta H b := by
  have aux (s : Finset ι) (x : ι → ℝ) (hx : ∀ j ∉ s, x j = b j) :
      theta H x ≤ drift ^ s.card * theta H b := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have he : x = b := funext fun j => hx j (by simp)
      simp [he]
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      refine (change_one hw x (Function.update x i (b i)) i
        (fun j hj => (Function.update_of_ne hj _ _).symm)).trans (mul_le_mul_right (ih _ ?_) _)
      intro j hj
      by_cases h : j = i
      · simp [h]
      · rw [Function.update_of_ne h, hx j (by simp [h,hj])]
  exact aux Finset.univ a (by simp)

theorem drift_pow {n : ℕ} (hn : n ≤ 2^24) :
    drift ^ n ≤ ENNReal.ofReal (1+1/2^133) := by
  rw [drift, ← ENNReal.ofReal_pow (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have bound (j : ℕ) (hj : j ≤ 2^24) : (1+1/2^158 : ℝ)^j ≤ 1 + (j:ℝ)/2^157 := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have h : j ≤ 2^24 := by omega
      have he : (j:ℝ) ≤ 2^24 := by exact_mod_cast h
      rw [pow_succ, Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_right (ih h) (by norm_num : (0:ℝ) ≤ 1+1/2^158)).trans ?_
      linarith
  have hr : (n:ℝ) ≤ 2^24 := by exact_mod_cast hn
  exact (bound n hn).trans (by linarith)

theorem shifted_ratio {H : Matrix ι ι ℝ} (hw : Wide H) (hn : Fintype.card ι ≤ 2^24)
    (a b : ι → ℝ) : theta H a ≤ ENNReal.ofReal (1+1/2^133) * theta H b :=
  (theta_ratio hw a b).trans (mul_le_mul_left (drift_pow hn) _)

end
end AdvancedEncryption.ExpLUT.Practical.Convolution

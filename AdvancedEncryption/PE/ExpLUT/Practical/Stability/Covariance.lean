import PE.ExpLUT.Practical.Stability.Quadratic

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Compare two normalized lattice Gaussians. Integer translations bound the
weighted square of the logarithmic derivative, with no lattice tail cutoff. -/

private theorem exp_pair (a t d : ℝ) (hd : d ≤ 1) :
    t^2 * Real.exp a ≤ 8 * (Real.exp (a+t-d/2) + Real.exp (a-t-d/2)) := by
  have h (u : ℝ) (hu : 0 ≤ u) :
      u^2 * Real.exp a ≤ 8 * Real.exp (a+u-d/2) := by
    have h₁ : u^2 ≤ 4 * Real.exp u := by
      have he := Real.add_one_le_exp (u/2)
      have he' := pow_le_pow_left₀ (by positivity) he 2
      rw [sq (Real.exp _), ← Real.exp_add, show u/2 + u/2 = u by ring] at he'
      nlinarith
    have h₂ : 1/2 ≤ Real.exp (-d/2) := by linarith [Real.add_one_le_exp (-d/2)]
    rw [sub_eq_add_neg, ← neg_div, Real.exp_add, Real.exp_add]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos a).le,
      mul_le_mul_of_nonneg_right h₂ (mul_pos (Real.exp_pos a) (Real.exp_pos u)).le]
  rcases le_total 0 t with ht|ht
  · linarith [h t ht, Real.exp_pos (a-t-d/2)]
  · have hn := h (-t) (neg_nonneg.mpr ht)
    rw [neg_sq, ← sub_eq_add_neg] at hn
    linarith [Real.exp_pos (a+t-d/2)]

variable [DecidableEq ι] {Q R : Matrix ι ι ℝ} {N : ℕ}

def jump (N : ℕ) (i : ι) : ι → ℤ := Pi.single i N

def density (Q : Matrix ι ι ℝ) (x : ι → ℤ) := Real.exp (-quad Q⁻¹ (realVec x) / 2)

theorem pair (hp : Q.PosDef) (hf : Floor Q N) (x : ι → ℤ) (i : ι) :
    ((N:ℝ) * (Q⁻¹ *ᵥ realVec x) i)^2 * density Q x ≤
      8 * (density Q (x - jump N i) + density Q (x + jump N i)) := by
  let v : ι → ℝ := (N:ℝ) • (Pi.single i 1)
  have he : realVec (jump N i) = v := by
    ext j
    by_cases h : j = i <;> simp [jump, realVec, v, h]
  have hm : realVec (x - jump N i) = realVec x - v := by rw [← he]; ext; simp [realVec]
  have ha : realVec (x + jump N i) = realVec x + v := by rw [← he]; ext; simp [realVec]
  have hd : quad Q⁻¹ v ≤ 1 := by
    have h := inverse_bound hp hf (Pi.single i 1)
    rw [dotProduct_single, Pi.single_eq_same, one_mul] at h
    unfold v
    rw [quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    exact h
  have ht : v ⬝ᵥ Q⁻¹ *ᵥ realVec x = N * (Q⁻¹ *ᵥ realVec x) i := by
    rw [dotProduct_comm]
    unfold v
    rw [dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
  unfold density
  rw [hm, ha, ← ht]
  convert exp_pair (-quad Q⁻¹ (realVec x)/2) (v ⬝ᵥ Q⁻¹ *ᵥ realVec x) _ hd using 1
  simp only [quad, mulVec_sub, mulVec_add, sub_dotProduct, add_dotProduct, dotProduct_sub,
    dotProduct_add, adjoint hp.inv (realVec x) v]
  ring_nf

variable {u : Accuracy}

theorem error_sum (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N)
    (h : Nearby u Q R N) (x : ι → ℤ) :
    weight Q x ≤ weight R x + ENNReal.ofReal (8*u.d) * ∑' i,
      (weight Q (x - jump N i) + weight Q (x + jump N i)) := by
  have hd := u.nonneg
  have he : density Q x ≤ density R x + 8*u.d * ∑ i,
      (density Q (x - jump N i) + density Q (x + jump N i)) := by
    let a := -quad Q⁻¹ (realVec x)/2
    let b := -quad R⁻¹ (realVec x)/2
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    rw [← Real.exp_add, sub_add_cancel] at ht
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => pair hp hf x i
    rw [← Finset.sum_mul, ← Finset.mul_sum] at hs
    have hi := mul_le_mul_of_nonneg_right (inverse_change hp hr hf h (realVec x))
      (show 0 ≤ density Q x from (Real.exp_pos _).le)
    change (b-a+1) * density Q x ≤ density R x at ht
    unfold a b at ht
    linarith only [ht,hi,mul_le_mul_of_nonneg_left hs hd]
  rw [tsum_fintype]
  have pos (y : ι → ℤ) : 0 ≤ density Q y := (Real.exp_pos _).le
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (show 0 ≤ density R x from (Real.exp_pos _).le) (by unfold density; positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
      (fun i _ => add_nonneg (pos _) (pos _))] at hh
  simp_rw [ENNReal.ofReal_add (pos _) (pos _)] at hh
  exact hh

theorem covariance_one (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N)
    (h : Nearby u Q R N)
    (f : (∑' x, weight Q x) ≠ ∞) (g : (∑' x, weight R x) ≠ ∞)
    (hz : (∑' x, weight R x) ≤ ∑' x, weight Q x) :
    CloseTo (PMF.normalize _ (weight_pos _) f) (PMF.normalize _ (weight_pos _) g)
      (ENNReal.ofReal (16 * Fintype.card ι * u.d)) := by
  let p := PMF.normalize _ (weight_pos _) f
  rw [closeTo_iff_tsum_tsub_le]
  refine le_trans (b := ∑' x, ENNReal.ofReal (8*u.d) *
    ∑' i, (p (x - jump N i) + p (x + jump N i))) (tsum_le_tsum ?_) ?_
  · intro x
    apply tsub_le_iff_right.mpr
    simp only [p, PMF.normalize_apply]
    rw [add_comm]
    refine (mul_le_mul_left (error_sum hp hr hf h x) _).trans ?_
    rw [add_mul, mul_assoc, ← ENNReal.tsum_mul_right]
    simp only [add_mul]
    exact add_le_add (mul_le_mul_right (ENNReal.inv_le_inv.mpr hz) _) le_rfl
  · rw [ENNReal.tsum_mul_left, tsum_comm]
    have e (i : ι) : (∑' x, (p (x - jump N i) + p (x + jump N i))) = 1+1 := by
      rw [tsum_add]
      exact congrArg₂ (· + ·) (((Equiv.subRight (jump N i)).tsum_eq p).trans p.tsum_coe)
        (((Equiv.addRight (jump N i)).tsum_eq p).trans p.tsum_coe)
    simp_rw [e]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hd := u.nonneg
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by rw [show 8*u.d * (↑(Fintype.card ι) * (1+1)) = 16 * Fintype.card ι * u.d by ring])

theorem covariance_tv (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N) (hg : Floor R N)
    (h : Nearby u Q R N)
    (f : (∑' x, weight Q x) ≠ ∞) (g : (∑' x, weight R x) ≠ ∞) :
    CloseTo (PMF.normalize _ (weight_pos _) f) (PMF.normalize _ (weight_pos _) g)
      (ENNReal.ofReal (16 * Fintype.card ι * u.d)) := by
  rcases le_total (∑' x, weight R x) (∑' x, weight Q x) with he|he
  · exact covariance_one hp hr hf h f g he
  · exact (covariance_one hr hp hg h.symm g f he).symm

end
end AdvancedEncryption.ExpLUT.Practical.Stability

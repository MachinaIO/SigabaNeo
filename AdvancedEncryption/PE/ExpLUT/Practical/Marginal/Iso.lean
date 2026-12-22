import PE.ExpLUT.Practical.Marginal.Gaussian

namespace AdvancedEncryption.ExpLUT.Practical.Source.Marginal
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {ι : Type} [Fintype ι] {p : Params}

theorem ratio_upper {D T r : ℝ} (hd : 0 < D) (ht : 0 < T)
    (hr : 0 < r) (h : D ≤ r^2*T) : ratio D T ≤ r := by
  have he := ratio_sq hd ht
  have h' := (mul_le_mul_iff_left₀ ht).mp (he.le.trans h)
  nlinarith [ratio_pos hd ht]

theorem ratio_lower {D T r : ℝ} (hd : 0 < D) (ht : 0 < T)
    (h : r^2*T ≤ D) : r ≤ ratio D T := by
  have he := ratio_sq hd ht
  have h' := (mul_le_mul_iff_left₀ ht).mp (h.trans he.ge)
  nlinarith [ratio_pos hd ht]

theorem probe_finite {α : Type} (μ : PMF α) {D : ℝ} (hd : 0 < D) (f : α → ℝ) :
    avg μ (fun x => probe D (f x)) ≠ ∞ :=
  ne_of_lt (((avg_mono μ fun x => probe_le hd (f x)).trans_eq (avg_const μ _)).trans_lt
    ENNReal.one_lt_top)

theorem spherical_test [DecidableEq ι] {μ : PMF (ι → ℤ)} {s : ℚ}
    {v a : ι → ℝ} {C : ℝ≥0∞} {D T : ℝ} (hs : 0 < s) (hu : 16 ≤ variance s)
    (hl : ∀ x, μ x = kernel (quad (iso ι s) (realVec x-a)) * C)
    (ht : T = D + variance s*(v ⬝ᵥ v)) (hd : 16 ≤ D)
    (hn : Fintype.card ι ≤ 2^24) (hv : ∀ i, 64*(v i)^2 ≤ D) :
    let E := (avg μ (fun x => probe D (v ⬝ᵥ realVec x))).toReal
    ratio D T * bell T (v ⬝ᵥ a) ≤ slack * E ∧ E ≤ slack * (ratio D T * bell T (v ⬝ᵥ a)) := by
  have hp := variance_pos hs
  have ha : (iso ι s).PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hp)
  have hw : iso ι s *ᵥ (variance s • v) = v := by
    rw [iso,smul_mulVec,one_mulVec,inv_smul_smul₀ hp.ne']
  refine gaussian ha hl hw ?_ hd hn (update_wide ?_ (by linarith) hv)
  · rw [dotProduct_smul,smul_eq_mul,ht]
  · intro i
    simp only [iso, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact ⟨by positivity,by rw [inv_eq_one_div]; gcongr⟩

theorem white_test [DecidableEq ι] {v : ι → ℝ} {D T r : ℝ}
    (hr : 0 < r) (ht : T = D + variance grid*(v ⬝ᵥ v)) (hd : 16 ≤ D)
    (hn : Fintype.card ι ≤ 2^24) (hv : ∀ i, 64*(v i)^2 ≤ D)
    (h : D ≤ r^2*T) :
    avg (sphereLaw ι grid_pos) (fun x => probe D (v ⬝ᵥ realVec x)) ≤ ENNReal.ofReal (slack*r) := by
  have hg : 16 ≤ variance grid := by norm_num [variance,grid]
  have hD : 0 < D := by linarith
  have hT : 0 < T := by
    rw [ht]
    exact add_pos_of_pos_of_nonneg hD (mul_nonneg (variance_pos grid_pos).le (dot_nonneg _))
  have hl (x : ι → ℤ) : sphereLaw ι grid_pos x =
      kernel (quad (iso ι grid) (realVec x-0)) * normFactor ι grid := by
    rw [sphereLaw_apply,sub_zero,iso_quad];rfl
  have h₁ := (spherical_test grid_pos hg hl ht hd hn hv).2
  simp only [dotProduct_zero,bell,ne_eq,not_false_eq_true,zero_pow,OfNat.ofNat_ne_zero,
    zero_div,neg_zero,Real.exp_zero,mul_one] at h₁
  rw [← ENNReal.ofReal_toReal (probe_finite _ hD _)]
  exact ENNReal.ofReal_le_ofReal (h₁.trans
    (mul_le_mul_of_nonneg_left (ratio_upper hD hT hr h) (by norm_num [slack])))

variable [DecidableEq ι]

def two (i j : ι) : ι → ℝ := Pi.single i 1 + Pi.single j 1

theorem two_dot (i j : ι) (x : ι → ℝ) : two i j ⬝ᵥ x = x i + x j := by
  simp [two,add_dotProduct]

theorem two_sq {i j : ι} (h : i ≠ j) : two i j ⬝ᵥ two i j = 2 := by
  rw [two_dot]
  simp [two,h,Ne.symm h]
  norm_num

omit [Fintype ι] in
theorem two_bound (i j k : ι) {D : ℝ} (hd : 256 ≤ D) : 64*(two i j k)^2 ≤ D := by
  simp only [two,Pi.add_apply,Pi.single_apply]
  split_ifs <;> linarith

theorem two_round {i j : ι} (hij : i ≠ j) {s : ℚ} (hs : 0 < s)
    (hu : 16 ≤ variance s) (c : ι → ℝ) {D : ℝ} (hd : 256 ≤ D) (hn : Fintype.card ι ≤ 2^24) :
    let T := D + 2*variance s
    let E := (avg (rounding hs c) (fun x => probe D ((x i + x j : ℤ):ℝ))).toReal
    ratio D T * bell T (c i + c j) ≤ slack * E ∧ E ≤ slack * (ratio D T * bell T (c i + c j)) := by
  have e := spherical_test (v := two i j) (D := D) (T := D+2*variance s) hs hu
    (rounding_apply hs hu c) (by rw [two_sq hij,mul_comm (variance s)]) (by linarith) hn
    (fun k => two_bound i j k hd)
  simpa only [two_dot,realVec,Int.cast_add] using e

end
end AdvancedEncryption.ExpLUT.Practical.Source.Marginal

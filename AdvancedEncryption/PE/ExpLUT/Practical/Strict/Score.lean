import PE.ExpLUT.Practical.SourceTVChecks

namespace AdvancedEncryption.ExpLUT.Practical.Source.Strict
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m d : ℕ}
variable {s γ K L U e t h g b δ : ℝ}

variable [DecidableEq ι] {Q R : Matrix ι ι ℝ} {N : ℕ} {u : Accuracy}

/-- Use the actual diagonal precision in the translation bound. -/
theorem adaptive (a t d A : ℝ) (hd : A*d ≤ 1) (ha : 1000 ≤ A) (hp : 0 < d) :
    A*t^2 * Real.exp a + (1.001*(2*A-A*d))*Real.exp a ≤
      1.001*A*(Real.exp (a+t-d/2)+Real.exp (a-t-d/2)) := by
  have h : 1000 ≤ d⁻¹ := by rw [le_inv_comm₀ (by norm_num) hp]; linarith [mul_le_mul_of_nonneg_right ha hp.le]
  have h₀ := score_raw a t d d⁻¹ (inv_mul_cancel₀ hp.ne').le h
  have hc := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ A*d from mul_nonneg (by linarith) hp.le)
  generalize Real.exp a = b, Real.exp (a+t-d/2) = c, Real.exp (a-t-d/2) = e at hc ⊢
  field_simp at hc
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ A by linarith)]

theorem diag_pair (hp : Q.PosDef) (hf : Floor Q N) (hn : 1000 ≤ (N:ℝ)^2)
    (x : ι → ℤ) (i : ι) :
    score Q N i x*density Q x + (1.001*(2*(N:ℝ)^2-(N:ℝ)^2*Q⁻¹ i i))*density Q x ≤
      1.001*(N:ℝ)^2*(density Q (x - jump 1 i) + density Q (x + jump 1 i)) := by
  let v : ι → ℝ := Pi.single i 1
  have he : realVec (jump 1 i) = v := by
    ext j; by_cases h : j = i <;> simp [jump,realVec,v,h]
  have hm : realVec (x - jump 1 i) = realVec x - v := by rw [← he]; ext; simp [realVec]
  have ha : realVec (x + jump 1 i) = realVec x + v := by rw [← he]; ext; simp [realVec]
  have hd : (N:ℝ)^2*quad Q⁻¹ v ≤ 1 := by
    have h := inverse_bound hp hf (Pi.single i 1)
    rw [dotProduct_single, Pi.single_eq_same, one_mul] at h
    exact h
  have ht : v ⬝ᵥ Q⁻¹ *ᵥ realVec x = (Q⁻¹ *ᵥ realVec x) i := by
    rw [dotProduct_comm]; unfold v; rw [dotProduct_single,mul_one]
  unfold Stability.density score
  rw [hm, ha,mul_pow, ← ht]
  have hv : (0:ι → ℝ) ≠ v := by
    intro he; have hh := congrFun he i; simp [v] at hh
  have hv' : 0 < quad Q⁻¹ v := by simpa [quad] using hp.inv.dotProduct_mulVec_pos hv.symm
  rw [← unit_quad (H := Q⁻¹) i]
  convert adaptive (-quad Q⁻¹ (realVec x)/2) (v ⬝ᵥ Q⁻¹ *ᵥ realVec x) _ _ hd hn hv' using 1
  simp only [quad,mulVec_sub,mulVec_add,sub_dotProduct,add_dotProduct,dotProduct_sub,
    dotProduct_add,adjoint hp.inv (realVec x) v]
  ring_nf

theorem diag_sum (hp : Q.PosDef) (hf : Floor Q N) (hn : 1000 ≤ (N:ℝ)^2)
    (f : (∑' x, weight Q x) ≠ ∞) (i : ι) :
    let p := PMF.normalize _ (weight_pos Q) f
    ∑' x, ENNReal.ofReal (score Q N i x) * p x ≤ ENNReal.ofReal (1.001*(N:ℝ)^2*Q⁻¹ i i) := by
  intro p
  have hi := inverse_bound hp hf (Pi.single i 1)
  rw [unit_quad,dotProduct_single, Pi.single_eq_same,one_mul] at hi
  have hdi : 0 ≤ Q⁻¹ i i := by rw [← unit_quad (H := Q⁻¹) i]; exact nonneg_quad hp.inv _
  let A := 1.001*(2*(N:ℝ)^2-(N:ℝ)^2*Q⁻¹ i i)
  let B := 1.001*(N:ℝ)^2
  have ha : 0 ≤ A := by unfold A; linarith
  have hb : 0 ≤ B := by unfold B; positivity
  have h (x : ι → ℤ) :
      ENNReal.ofReal (score Q N i x)*p x + ENNReal.ofReal A*p x ≤
      ENNReal.ofReal B*(p (x-jump 1 i)+p (x+jump 1 i)) := by
    have he := ENNReal.ofReal_le_ofReal (diag_pair hp hf hn x i)
    have hd (y : ι → ℤ) : 0 ≤ density Q y := (Real.exp_pos _).le
    have hs : 0 ≤ score Q N i x := sq_nonneg _
    rw [ENNReal.ofReal_add (mul_nonneg hs (hd x)) (mul_nonneg ha (hd x)),
      ENNReal.ofReal_mul hs,ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_add (hd _) (hd _)] at he
    simp only [p,PMF.normalize_apply,← mul_assoc,← add_mul]
    rw [← add_mul] at he
    exact mul_le_mul_left he _
  have he := tsum_le_tsum h
  have hm : (∑' x, p (x-jump 1 i)) = 1 := ((Equiv.subRight (jump 1 i)).tsum_eq p).trans p.tsum_coe
  have ha' : (∑' x, p (x+jump 1 i)) = 1 := ((Equiv.addRight (jump 1 i)).tsum_eq p).trans p.tsum_coe
  rw [tsum_add, ENNReal.tsum_mul_left,p.tsum_coe,mul_one,ENNReal.tsum_mul_left,
    tsum_add,hm,ha'] at he
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := A))).mp
  refine he.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) ha,mul_add,mul_one,← ENNReal.ofReal_add hb hb]
  exact ENNReal.ofReal_le_ofReal (by unfold A B; linarith)

theorem trace_score (hp : Q.PosDef) (hf : Floor Q N) (hn : 1000 ≤ (N:ℝ)^2)
    (f : (∑' x, weight Q x) ≠ ∞) {D : ℝ} (hD : (N:ℝ)^2 * (Q⁻¹).trace ≤ D) :
    (∑' x, scoreWeight Q N x) ≤ ENNReal.ofReal (1.001*D) * ∑' x,weight Q x := by
  unfold scoreWeight
  rw [tsum_comm,tsum_fintype]
  refine (Finset.sum_le_sum (g := fun i =>
    ENNReal.ofReal (1.001*(N:ℝ)^2*Q⁻¹ i i) * ∑' x,weight Q x) ?_).trans ?_
  · intro i _
    have ht := mul_le_mul_left (diag_sum hp hf hn f i) (∑' x, weight Q x)
    simp only [PMF.normalize_apply, ← ENNReal.tsum_mul_right, mul_assoc,
      ENNReal.inv_mul_cancel (weight_pos Q) f, mul_one] at ht
    simpa only [mul_assoc] using ht
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg,← Finset.mul_sum,mul_assoc]
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 1.001))) _
  · intro i _
    rw [← unit_quad (H := Q⁻¹) i]
    exact mul_nonneg (by positivity) (nonneg_quad hp.inv _)

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict

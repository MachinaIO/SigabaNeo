import PE.ExpLUT.Practical.FastTransform.Orthogonal

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable {Q R : Matrix ι ι ℝ} {N : ℕ} {u : Accuracy}
variable {V : ι → ι → ℝ} {D : ℝ}

def directional (Q : Matrix ι ι ℝ) (N : ℕ) (v : ι → ℝ) (x : ι → ℤ) :=
  ((N:ℝ)*(v ⬝ᵥ Q⁻¹ *ᵥ realVec x))^2

def tilted (Q : Matrix ι ι ℝ) (v : ι → ℝ) (x : ι → ℤ) :=
  Real.exp (-quad Q⁻¹ (realVec x - v)/2)

theorem directional_pair (hp : Q.PosDef) (hf : Floor Q N) (hn : 1000 ≤ (N:ℝ)^2)
    (x : ι → ℤ) {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) :
    directional Q N v x * Stability.density Q x + (1.001*(2*(N:ℝ)^2-1))*Stability.density Q x ≤
      1.001*(N:ℝ)^2*(tilted Q v x + tilted Q (-v) x) := by
  have hd := inverse_bound hp hf v
  rw [hv] at hd
  unfold Stability.density directional tilted
  rw [mul_pow,sub_neg_eq_add]
  convert score_raw (-quad Q⁻¹ (realVec x)/2) (v ⬝ᵥ Q⁻¹ *ᵥ realVec x) _ _ hd hn using 1
  simp only [quad,mulVec_sub,mulVec_add,sub_dotProduct,add_dotProduct,dotProduct_sub,
    dotProduct_add,adjoint hp.inv (realVec x) v]
  ring_nf

theorem directional_sum (hp : Q.PosDef) (hf : Floor Q N) (hn : 1000 ≤ (N:ℝ)^2)
    (hn' : (N:ℝ)^2 ≤ 10^20) (hc : Fintype.card ι ≤ 2^24)
    (f : (∑' x, weight Q x) ≠ ∞) {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) :
    (∑' x, ENNReal.ofReal (directional Q N v x)*weight Q x) ≤
      ENNReal.ofReal 1.002 * ∑' x, weight Q x := by
  let A := 1.001*(2*(N:ℝ)^2-1)
  let B := 1.001*(N:ℝ)^2
  have ha : 0 ≤ A := by unfold A; linarith
  have hb : 0 ≤ B := by unfold B; positivity
  have h (x : ι → ℤ) :
      ENNReal.ofReal (directional Q N v x)*weight Q x + ENNReal.ofReal A*weight Q x ≤
      ENNReal.ofReal B*(ENNReal.ofReal (tilted Q v x)+ENNReal.ofReal (tilted Q (-v) x)) := by
    have he := ENNReal.ofReal_le_ofReal (directional_pair hp hf hn x hv)
    have hd : 0 ≤ Stability.density Q x := (Real.exp_pos _).le
    have ht (w : ι → ℝ) : 0 ≤ tilted Q w x := (Real.exp_pos _).le
    have hs : 0 ≤ directional Q N v x := sq_nonneg _
    rw [ENNReal.ofReal_add (mul_nonneg hs hd) (mul_nonneg ha hd),
      ENNReal.ofReal_mul hs,ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_add (ht _) (ht _)] at he
    exact he
  have he := tsum_le_tsum h
  have hw : Wide Q⁻¹ := by
    intro i
    have hl := inverse_bound hp hf (Pi.single i 1)
    simp [quad,dotProduct_single,single_dotProduct] at hl
    exact ⟨hp.inv.diag_pos,by linarith [Real.pi_gt_three,
      mul_le_mul_of_nonneg_right hn (hp.inv.diag_pos (i := i)).le]⟩
  have ht (w : ι → ℝ) : (∑' x, ENNReal.ofReal (tilted Q w x)) ≤
      ENNReal.ofReal smooth * ∑' x, weight Q x := by
    have hs := shifted_ratio hw hc w 0
    rw [show theta Q⁻¹ 0 = ∑' x, weight Q x by simp [theta,weight]] at hs
    exact hs
  rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,tsum_add] at he
  apply (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := A)) f)).mp
  refine he.trans ((mul_le_mul_right (add_le_add (ht v) (ht (-v))) _).trans ?_)
  rw [← add_mul,← mul_assoc,← add_mul,← ENNReal.ofReal_add (by norm_num) ha,
    ← ENNReal.ofReal_add (by unfold smooth; positivity) (by unfold smooth; positivity),
    ← ENNReal.ofReal_mul hb]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by unfold A B smooth;linarith)) _

def axisScore (Q R : Matrix ι ι ℝ) (N : ℕ) (v : ι → ℝ) (x : ι → ℤ) :=
  diff Q R N v ^ 2 * directional Q N v x

def axisWeight (Q R : Matrix ι ι ℝ) (N : ℕ) (V : ι → ι → ℝ) (x : ι → ℤ) :=
  ∑' i, ENNReal.ofReal (axisScore Q R N (V i) x) * weight Q x

theorem axis_sum (hp : Q.PosDef) (hf : Floor Q N) (hn : 1000 ≤ (N:ℝ)^2)
    (hn' : (N:ℝ)^2 ≤ 10^20) (hc : Fintype.card ι ≤ 2^24)
    (f : (∑' x, weight Q x) ≠ ∞) (h : Frobenius Q R N D) (hv : Ortho V) :
    (∑' x, axisWeight Q R N V x) ≤ ENNReal.ofReal (1.002*D) * ∑' x,weight Q x := by
  unfold axisWeight axisScore
  simp only [ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
  rw [tsum_comm,tsum_fintype]
  refine (Finset.sum_le_sum (g := fun i =>
    ENNReal.ofReal (diff Q R N (V i)^2)*(ENNReal.ofReal 1.002*∑' x, weight Q x)) ?_).trans ?_
  · intro i _
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (directional_sum hp hf hn hn' hc f (hv.unit i)) _
  rw [← Finset.sum_mul,← mul_assoc,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    mul_comm _ (ENNReal.ofReal 1.002),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1.002)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (h.sum hv hn) (by norm_num))) _

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

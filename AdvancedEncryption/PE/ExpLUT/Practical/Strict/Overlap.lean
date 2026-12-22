import PE.ExpLUT.Practical.Strict.Trace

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
variable {D : ℝ}
def traceLoss (u : Accuracy) (D : ℝ) := 0.1251*u.d^2*(1.001*D)

theorem sum_overlap (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N) (hg : Floor R N)
    (hx : (N:ℝ)^2 * (Q⁻¹).trace ≤ D) (hy' : (N:ℝ)^2 * (R⁻¹).trace ≤ D)
    (h : Nearby u Q R N) (hd : 0 < u.d) (hu : u.d ≤ 1/1001) (hn : 1000 ≤ (N:ℝ)^2) (hc : Fintype.card ι ≤ 2^24)
    (f : (∑' x, weight Q x) ≠ ∞) (g : (∑' x, weight R x) ≠ ∞) :
    let Z := (∑' x,weight Q x)*(∑' y,weight R y)
    Z ≤ ENNReal.ofReal smooth * (∑' x,meanWeight Q R x)^2 +
      ENNReal.ofReal (traceLoss u D)*Z := by
  intro Z
  have he : (∑' x, ∑' y,mixed Q R x y) ≤
      ENNReal.ofReal smooth * (∑' x,meanWeight Q R x)^2 := by
    rw [← sum_pair,sq,← sum_product,← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    simp only [mixed,add_sub_cancel]
    exact mixed_sum hp hr (precision_wide hp hr hf hg hn) hc z
  have hy (x : ι → ℤ) : (∑' y, mixed Q R x (-y)) = ∑' y, mixed Q R x y :=
    (Equiv.neg _).tsum_eq (mixed Q R x)
  have hm := tsum_le_tsum fun x => tsum_le_tsum fun y => point_mix hp hr hf hg h hd hu x y
  simp_rw [tsum_add,ENNReal.tsum_mul_left,tsum_add,hy,ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right] at hm
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [mul_add,two_mul (ENNReal.ofReal smooth * _)]
  refine hm.trans (add_le_add (add_le_add he he) ?_)
  rw [traceLoss,ENNReal.ofReal_mul (show 0 ≤ 0.1251*u.d^2 by positivity)]
  refine le_trans (mul_le_mul_right (add_le_add (mul_le_mul_left (trace_score hp hf hn f hx) _)
    (mul_le_mul_right (trace_score hr hg hn g hy') _)) _) ?_
  unfold Z
  exact le_of_eq (by ring)

theorem trace_hellinger (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N) (hg : Floor R N)
    (hx : (N:ℝ)^2 * (Q⁻¹).trace ≤ D) (hy' : (N:ℝ)^2 * (R⁻¹).trace ≤ D)
    (h : Nearby u Q R N) (hd : 0 < u.d) (hu : u.d ≤ 1/1001) (hn : 1000 ≤ (N:ℝ)^2) (hc : Fintype.card ι ≤ 2^24)
    (f : (∑' x,weight Q x) ≠ ∞) (g : (∑' x,weight R x) ≠ ∞)
    (dp : 0 ≤ D) {c : ℝ} (cl : 0 < c) (cu : c ≤ 1) (hcost : smooth*(1-c^2) + traceLoss u D ≤ 1) :
    CloseTo (PMF.normalize _ (weight_pos _) f) (PMF.normalize _ (weight_pos _) g)
      (ENNReal.ofReal c) := by
  have fm := mean_finite f g
  have hz := mean_pos Q R
  let A := (∑' x,weight Q x).toReal
  let B := (∑' x,weight R x).toReal
  let Z := (∑' x,meanWeight Q R x).toReal
  have ha : 0 < A := ENNReal.toReal_pos (weight_pos _) f
  have hb : 0 < B := ENNReal.toReal_pos (weight_pos _) g
  have hm : 0 < Z := ENNReal.toReal_pos hz fm
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top fm),ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top f g)⟩)
      (sum_overlap hp hr hf hg hx hy' h hd hu hn hc f g)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top fm))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top f g))] at ht
  have hs : 0 < smooth := by unfold smooth; positivity
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hs.le,
    ENNReal.toReal_ofReal (show 0 ≤ traceLoss u D by unfold traceLoss;positivity)] at ht
  change A*B ≤ smooth*Z^2 + traceLoss u D*(A*B) at ht
  have he : (1-c^2)*(A*B) ≤ Z^2 := by
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith [mul_le_mul_of_nonneg_right hcost (mul_pos ha hb).le]
  apply event_hellinger _ _ (PMF.normalize _ hz fm) cl cu
  intro x
  simp only [PMF.normalize_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,mul_pow,
    ← ENNReal.toReal_pow,mean_square]
  change (1-c^2)*(((weight Q x).toReal*(weight R x).toReal)*Z⁻¹^2) ≤
    (weight Q x).toReal*A⁻¹*((weight R x).toReal*B⁻¹)
  field_simp
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ (weight Q x).toReal*(weight R x).toReal by positivity)]

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict

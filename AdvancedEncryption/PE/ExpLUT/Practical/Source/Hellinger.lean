import PE.ExpLUT.Practical.Source.Fibers

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable [DecidableEq ι] {Q R : Matrix ι ι ℝ} {N : ℕ} {u : Accuracy}

theorem mean_square (Q R : Matrix ι ι ℝ) (x : ι → ℤ) :
    meanWeight Q R x ^ 2 = weight Q x * weight R x := by
  rw [sq,meanWeight,weight,weight,← kernel_add,← kernel_add,midpoint,precisionSum,quad,add_mulVec,
    dotProduct_add,quad,quad]
  congr 1
  ring

theorem mean_finite (f : (∑' x, weight Q x) ≠ ∞) (g : (∑' x,weight R x) ≠ ∞) :
    (∑' x,meanWeight Q R x) ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (b := ∑' x,(weight Q x+weight R x)) (tsum_le_tsum ?_) ?_)
  · intro x
    unfold meanWeight midpoint precisionSum weight kernel
    unfold quad
    rw [add_mulVec,dotProduct_add]
    rcases le_total (realVec x ⬝ᵥ Q⁻¹ *ᵥ realVec x) (realVec x ⬝ᵥ R⁻¹ *ᵥ realVec x) with h|h
    · exact le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))) le_self_add
    · exact le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))) le_add_self
  · rw [tsum_add]; exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨f,g⟩)

theorem mean_pos (Q R : Matrix ι ι ℝ) : (∑' x,meanWeight Q R x) ≠ 0 := by
  refine ne_of_gt (lt_of_lt_of_le ?_ (le_tsum (meanWeight Q R) 0))
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem event_hellinger {α : Type} (p q m : PMF α) {c : ℝ} (hp : 0 < c) (hc : c ≤ 1)
    (h : ∀ x, (1-c^2)*(m x).toReal^2 ≤ (p x).toReal*(q x).toReal) :
    CloseTo p q (ENNReal.ofReal c) := by
  let mass (P : PMF α) (E : Set α) := (P.toOuterMeasure E).toReal
  have bound (F : Set α) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b = 1-c^2) :
      2*(1-c^2)*mass m F ≤ a*mass p F + b*mass q F := by
    have he (P : PMF α) : HasSum (fun i => (F.indicator (fun z => P z) i).toReal) (mass P F) := by
      have ht := PMF.toOuterMeasure_ne_top P F
      unfold mass
      rw [PMF.toOuterMeasure_apply] at ht ⊢
      rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ht)]
      exact ENNReal.hasSum_toReal ht
    refine hasSum_le ?_ ((he m).mul_left _) (((he p).mul_left _).add ((he q).mul_left _))
    intro x
    by_cases hx : x ∈ F
    · simp only [Set.indicator_of_mem hx]
      have he := h x
      rw [← hab] at he ⊢
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg ha hb),
        sq_nonneg (a*(p x).toReal - b*(q x).toReal)]
    · simp [hx]
  intro E
  have comp (P : PMF α) : mass P E + mass P Eᶜ = 1 := PMF.toOuterMeasure_toReal_add_compl _ _
  rw [← ENNReal.toReal_le_toReal (PMF.toOuterMeasure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  change mass p E ≤ mass q E + c
  apply (mul_le_mul_iff_right₀ hp).mp
  have hb := bound E (1-c) (1+c) (by linarith) (by linarith) (by ring)
  have hb' := bound Eᶜ (1+c) (1-c) (by linarith) (by linarith) (by ring)
  linarith only [hb,hb',congrArg (fun z => (1-c^2)*z) (comp m),
    congrArg (fun z => (1+c)*z) (comp p),congrArg (fun z => (1-c)*z) (comp q)]

theorem hellinger (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N) (hg : Floor R N)
    (h : Nearby u Q R N) (hd : 0 < u.d) (hu : u.d ≤ 1/1001) (hn : 1000 ≤ (N:ℝ)^2) (hc : Fintype.card ι ≤ 2^24)
    (f : (∑' x,weight Q x) ≠ ∞) (g : (∑' x,weight R x) ≠ ∞)
    {c : ℝ} (cl : 0 < c) (cu : c ≤ 1) (hcost : smooth*(1-c^2) + meanLoss u ι ≤ 1) :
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
      (total_mix hp hr hf hg h hd hu hn hc f g)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top fm))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top f g))] at ht
  have hs : 0 < smooth := by unfold smooth; positivity
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hs.le,
    ENNReal.toReal_ofReal (show 0 ≤ meanLoss u ι by unfold meanLoss;positivity)] at ht
  change A*B ≤ smooth*Z^2 + meanLoss u ι*(A*B) at ht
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
end AdvancedEncryption.ExpLUT.Practical.Source

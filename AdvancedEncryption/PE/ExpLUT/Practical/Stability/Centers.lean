import PE.ExpLUT.Practical.Stability.Linear

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! A joint displacement bound using a reflected Gaussian and a weighted
arithmetic-geometric mean inequality for the two complementary events. -/
open Cslib.Probability

variable (a₀ : Accuracy)
private def loss := 1 - a₀.c^2/8

private theorem event_tv {α : Type} (p q r : PMF α)
    (h : ∀ x, (loss a₀ * (p x).toReal)^2 ≤ (q x).toReal * (r x).toReal) :
    CloseTo p q (ENNReal.ofReal (3*a₀.c/4)) := by
  let m (P : PMF α) (E : Set α) := (P.toOuterMeasure E).toReal
  have bound (F : Set α) (u : ℝ) :
      2*u*loss a₀ * m p F ≤ u^2 * m q F + m r F := by
    have he (P : PMF α) :
        HasSum (fun i => (F.indicator (fun z => P z) i).toReal) (m P F) := by
      have ht := PMF.toOuterMeasure_ne_top P F
      unfold m
      rw [PMF.toOuterMeasure_apply] at ht ⊢
      rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ht)]
      exact ENNReal.hasSum_toReal ht
    refine hasSum_le ?_ ((he p).mul_left _) (((he q).mul_left _).add (he r))
    intro x
    by_cases hx : x ∈ F
    · simp only [Set.indicator_of_mem hx]
      have aux : (u^2 * (q x).toReal + (r x).toReal)^2 ≥ (2*u*loss a₀ * (p x).toReal)^2 := by
        nlinarith only [sq_nonneg (u^2 * (q x).toReal - (r x).toReal),
          mul_le_mul_of_nonneg_left (h x) (sq_nonneg u)]
      nlinarith [show 0 ≤ u^2 * (q x).toReal + (r x).toReal by positivity]
    · simp [hx]
  have cp := positive a₀
  intro E
  have comp (P : PMF α) : m P E + m P Eᶜ = 1 :=
    PMF.toOuterMeasure_toReal_add_compl _ _
  have up (P : PMF α) : m P E ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one P E)).trans
      ENNReal.toReal_one.le
  rw [← ENNReal.toReal_le_toReal (PMF.toOuterMeasure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  change m _ _ ≤ m _ _ + _
  have h₁ := bound E (1+a₀.c/2)
  have h₂ := bound Eᶜ 1
  unfold loss at h₁ h₂
  apply le_of_mul_le_mul_left _ cp
  linarith only [h₁, h₂, comp p, comp q, comp r,
    congrArg (fun t : ℝ => t * a₀.c^2) (comp p),
    mul_le_mul_of_nonneg_left (up q) (sq_nonneg a₀.c),
    mul_le_mul_of_nonneg_left (up p) (pow_nonneg cp.le 3),
    mul_le_mul_of_nonneg_left a₀.hi (sq_nonneg a₀.c), sq_nonneg a₀.c]

variable [DecidableEq ι] {t : ℚ}

theorem centers_tv (ht : 0 < t) (hu : 16 ≤ variance t) (hn : Fintype.card ι ≤ 2^24)
    (a b : ι → ℝ) (he : (a-b) ⬝ᵥ (a-b) ≤ 2*a₀.c^2) :
    CloseTo (rounding ht a) (rounding ht b) (ENNReal.ofReal (3*a₀.c/4)) := by
  let c := a + (a-b)
  apply event_tv a₀ _ _ (rounding ht c)
  intro x
  let w (y : ι → ℝ) := Real.exp (-quad (iso ι t) (realVec x - y) / 2)
  let m := mass (iso ι t)
  have hm (u) : 0 < m u := mass_pos (iso_wide ht hu) ht (fun y => (iso_quad t y).ge) u
  have e (u) : (rounding ht u x).toReal = w u / m u := by
    rw [rounding_apply ht hu, ENNReal.toReal_mul, ENNReal.toReal_inv, kernel,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mass_eq, div_eq_mul_inv (w u)]
  let k := Real.exp (-quad (iso ι t) (a-b) / 2)
  have cp := positive a₀
  have hl : 0 ≤ loss a₀ := by unfold loss; nlinarith [a₀.hi]
  have hk : loss a₀ * (1 + 1/2^133) ≤ k := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [iso_quad]
    have h : (a-b) ⬝ᵥ (a-b) / variance t ≤ a₀.c^2/8 := by
      rw [div_le_iff₀ (variance_pos ht)]; linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg a₀.c)]
    unfold loss
    linarith [pow_le_pow_left₀ (by norm_num) a₀.lo 2]
  have low (u) : loss a₀ * (w a / m a) ≤ k * w a / m u := by
    have hr : m u ≤ (1+1/2^133) * m a :=
      (div_le_iff₀ (hm a)).mp (mass_ratio (iso_wide ht hu) ht (fun y => (iso_quad t y).ge) hn u a)
    have ha : 0 < w a := Real.exp_pos _
    rw [← mul_div_assoc, div_le_div_iff₀ (hm _) (hm _)]
    refine (mul_le_mul_of_nonneg_left hr (mul_nonneg hl ha.le)).trans ?_
    rw [← mul_assoc, mul_right_comm (loss a₀)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk ha.le) (hm a).le
  have id : k * w a * (k * w a) = w b * w c := by
    unfold k w c
    simp only [← Real.exp_add, iso_quad, dotProduct_sub, sub_dotProduct, add_dotProduct,
      dotProduct_add]
    congr 1
    ring
  simp only [e, sq]
  refine (mul_le_mul (low b) (low c) (by
    have := hm a; unfold w; positivity) (by
    have := hm b; unfold k w; positivity)).trans ?_
  rw [div_mul_div_comm, id, div_mul_div_comm]

end
end AdvancedEncryption.ExpLUT.Practical.Stability

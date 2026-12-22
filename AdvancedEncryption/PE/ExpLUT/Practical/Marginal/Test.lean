import PE.ExpLUT.Practical.StrictChecks

namespace AdvancedEncryption.ExpLUT.Practical.Source.Marginal
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {ι : Type} [Fintype ι] {p : Params}

variable {α β : Type}
def avg (μ : PMF α) (f : α → ℝ≥0∞) := ∑' x, μ x * f x

theorem avg_map (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    avg (μ.map g) f = avg μ (fun x => f (g x)) := by
  classical
  unfold avg
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  exact tsum_congr fun x => by simp [ite_mul]

theorem avg_bind (μ : PMF α) (g : α → PMF β) (f : β → ℝ≥0∞) :
    avg (μ.bind g) f = avg μ (fun x => avg (g x) f) := by
  unfold avg
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]

theorem avg_mono (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : avg μ f ≤ avg μ g :=
  tsum_le_tsum fun x => mul_le_mul_right (h x) _

theorem avg_const (μ : PMF α) (a : ℝ≥0∞) : avg μ (fun _ => a) = a := by
  rw [avg, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem avg_add (μ : PMF α) (f g : α → ℝ≥0∞) :
    avg μ (fun x => f x + g x) = avg μ f + avg μ g := by
  simp only [avg,mul_add,tsum_add]

theorem avg_scale (μ : PMF α) (a : ℝ≥0∞) (f : α → ℝ≥0∞) :
    avg μ (fun x => a * f x) = a * avg μ f := by
  simp only [avg, mul_left_comm _ a, ENNReal.tsum_mul_left]

theorem avg_good (μ : PMF α) {f g : α → ℝ≥0∞} {E : Set α}
    (hf : ∀ x, f x ≤ 1) (h : ∀ x ∈ E, f x ≤ g x) : avg μ f ≤ avg μ g + μ.toOuterMeasure Eᶜ := by
  rw [avg, avg, PMF.toOuterMeasure_apply, ← tsum_add]
  apply tsum_le_tsum
  intro x
  dsimp only
  by_cases hx : x ∈ E
  · exact (mul_le_mul_right (h x hx) _).trans le_self_add
  · rw [Set.indicator_of_mem (show x ∈ Eᶜ from hx)]
    exact (mul_le_mul_right (hf x) _).trans (by rw [mul_one]; exact le_add_self)

/-- A [0,1]-valued test is dominated by the event comparison at the positive part. -/
theorem avg_close {μ ν : PMF α} {δ : ℝ≥0∞} (h : CloseTo μ ν δ)
    {f : α → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) : avg μ f ≤ avg ν f + δ := by
  classical
  let E := {x | ν x ≤ μ x}
  apply (ENNReal.add_le_add_iff_left (ν.toOuterMeasure_ne_top E)).mp
  calc
    _ ≤ avg ν f + μ.toOuterMeasure E := by
      rw [avg,avg,PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,← tsum_add,← tsum_add]
      apply tsum_le_tsum
      intro x
      dsimp only
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
        have he : ν x + (μ x - ν x) = μ x := add_tsub_cancel_of_le hx
        rw [← he]
        rw [add_mul]
        have hl := mul_le_mul_right (hf x) (μ x - ν x)
        rw [mul_one] at hl
        exact (add_le_add le_rfl (add_le_add le_rfl hl)).trans_eq (by ac_rfl)
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_add, add_zero]
        exact mul_le_mul_left (le_of_not_ge hx) _
    _ ≤ _ := (add_le_add le_rfl (h E)).trans_eq (by ac_rfl)

def bell (D x : ℝ) := Real.exp (-(x^2/D)/2)
def probe (D x : ℝ) := ENNReal.ofReal (bell D x)
theorem bell_pos (D x : ℝ) : 0 < bell D x := Real.exp_pos _
theorem bell_le {D : ℝ} (h : 0 < D) (x : ℝ) : bell D x ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (by norm_num))
theorem probe_le {D : ℝ} (h : 0 < D) (x : ℝ) : probe D x ≤ 1 := by
  simpa [probe] using ENNReal.ofReal_le_ofReal (bell_le h x)

def spanG (D : ℝ) := Real.sqrt (2*Real.pi*D)
theorem span_pos {D : ℝ} (hd : 0 < D) : 0 < spanG D := by unfold spanG; positivity

theorem scalar_band {D : ℝ} (hd : 16 ≤ D) (a : ℝ) :
    (∑' y : ℤ, probe D (y-a)) ∈ Set.Icc
      (ENNReal.ofReal (spanG D*(1-1/2^160))) (ENNReal.ofReal (spanG D*(1+1/2^160))) := by
  have hp : 0 < D := by linarith
  have hw : 8 ≤ spanG D := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have e (y : ℤ) : probe D (y-a) = LimbMass.rho (spanG D) (y-a) := by
    unfold probe bell LimbMass.rho spanG
    rw [Real.sq_sqrt (by positivity)]
    congr 2
    have := Real.pi_pos
    field_simp
  simp_rw [e]
  rw [scalar_sum (span_pos hp)]
  have h := Smoothing.shifted hw (CenterError.pt a)
  rw [Smoothing.unit_covolume,div_one] at h
  exact ⟨ENNReal.ofReal_le_ofReal h.1, ENNReal.ofReal_le_ofReal h.2⟩

end
end AdvancedEncryption.ExpLUT.Practical.Source.Marginal

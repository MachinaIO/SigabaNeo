import PE.ExpLUT.Practical.Strict.Pair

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

/-- Real Gram matrix of the implemented roots, divided by n. -/
def innerRow (P : Profile p) (i l : Fin p.n) : ℝ :=
  (∑ j, (conj (P.roots j i) * P.roots j l).re) / p.n

theorem bottom_model (I : Input p) (P : Profile p) (x : Seed p → ℝ)
    (k : Fin p.tau) (i : Fin p.n) :
    model I P x (.inr k,i) =
      bottomRoot P * (∑ l, innerRow P i l * x (index (.inr k) l)) := by
  change (∑ j, conj (P.roots j i) *
    ((∑ l, P.roots j l*(x (index (.inr k) l):ℂ)) * (bottomRoot P:ℂ))).re / p.n = _
  simp only [Finset.sum_mul,Finset.mul_sum,Complex.re_sum,Finset.sum_div,innerRow,div_mul_eq_mul_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

def bottomCost (P : Profile p) :=
  LDL.ulp (bits P) + (4*LDL.ulp (bits P) +
    1.001*(1.415*LDL.ulp (bits P)+whiteCap P*|bottomRoot P|))

theorem bottom_component (I : Input p) (P : Profile p) (ht : Table P d e)
    (hg : P.grid = 48) (hc : P.seedCut = radius) {z : Seed p → ℤ}
    (hz : z ∈ good (Seed p)) (k : Fin p.tau) (i : Fin p.n) :
    |decoded I P z (.inr k,i) - model I P (input z) (.inr k,i)| ≤ bottomCost P := by
  let b := bottomRoot P
  let f j := conj (P.roots j i)
  let x j := white P (residues P z) (.inr k) j * (b:ℂ)
  let y j := forward P (input z) (.inr k) j * (b:ℂ)
  let X j := LDL.times (bits P) (f j) (LDL.roundC (bits P) (x j))
  let Y j := f j * y j
  let h := 4*LDL.ulp (bits P) + 1.001*(1.415*LDL.ulp (bits P)+whiteCap P*|b|)
  have he (j) : ‖X j - Y j‖ ≤ h := by
    have hh : ‖f j‖ ≤ 1.001 := by
      rw [show f j = _ from (rfl : f j = conj (P.roots j i)),Complex.norm_conj]
      have h₁ : ‖idealRoots p d j i‖ = 1 := by simp [idealRoots,norm_pow,unit_root]
      linarith [norm_sub_norm_le (P.roots j i) (idealRoots p d j i),ht.near j i,ht.small]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f j * LDL.roundC (bits P) (x j)) _).trans
      (add_le_add (times_err _ _ _) ?_)
    unfold Y
    rw [← mul_sub,norm_mul]
    refine mul_le_mul hh ((norm_sub_le_norm_sub_add_norm_sub _ (x j) _).trans
      (add_le_add (round_tight _ _) ?_)) (norm_nonneg _) (by norm_num)
    unfold x y
    rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (round_white P hg hc hz _ _) (abs_nonneg _)
  have hn : 0 < (p.n:ℝ) := by rw [ht.size];positivity
  let v := (∑ j, X j).re / p.n
  change |quantize (bits P) v - (∑ j, Y j).re / p.n| ≤ LDL.ulp (bits P) + h
  refine (abs_sub_le _ v _).trans (add_le_add (quantize_error _ _) ?_)
  unfold v
  rw [← sub_div,← Complex.sub_re,← Finset.sum_sub_distrib,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun j _ => he j).trans ?_))
  simp [mul_comm]

theorem calendar_bottom (I : Input calendar) {z : Seed calendar → ℤ}
    (hz : z ∈ good (Seed calendar)) (k : Fin calendar.tau) (i : Fin calendar.n) :
    |decoded I calendarProfile z (.inr k,i) -
      bottomRoot calendarProfile * (∑ l, innerRow calendarProfile i l * input z (index (.inr k) l))|
    ≤ 26/10^16 * bottomRoot calendarProfile := by
  rw [← bottom_model]
  refine (bottom_component I _ calendar_table_bound calendar_surrogate.whiteGrid
    calendar_surrogate.seed hz k i).trans ?_
  have hb := (calendar_raw calendarProfile rfl rfl rfl rfl).2.1
  have hf : bits calendarProfile = 64 := rfl
  norm_num [bottomCost,whiteCap,hb,hf,calendar,LDL.ulp]

theorem amplified :
    let f := fun l => innerRow calendarProfile first l + innerRow calendarProfile second l
    2*(1+3/10^14:ℝ)^2 ≤ f ⬝ᵥ f := by
  intro f
  have he : (f first + f second) * calendar.n = duplex calendar calendarProfile.roots first second := by
    have hn : (calendar.n:ℝ) ≠ 0 := by norm_num [calendar]
    unfold f innerRow duplex
    simp only [add_mul,div_mul_cancel₀ _ hn,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have h₀ := drift_cert
  rw [← he] at h₀
  have hn : (0:ℝ) < calendar.n := by norm_num [calendar]
  have h₁ := (mul_le_mul_iff_left₀ hn).mp h₀
  have h₂ : f first^2 + f second^2 ≤ f ⬝ᵥ f := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => f i * f i)
      (Finset.subset_univ ({first,second} : Finset (Fin calendar.n))) (fun i _ _ => mul_self_nonneg _)
    rw [Finset.sum_pair (by decide : first ≠ second)] at h
    simpa only [sq,dotProduct] using h
  nlinarith only [sq_nonneg (f first-f second),h₂,
    pow_le_pow_left₀ (by norm_num) h₁ 2]

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict

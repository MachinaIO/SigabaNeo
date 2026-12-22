import PE.ExpLUT.Practical.FastTransform.Safety

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable {s γ K L U e t h g b δ : ℝ}

def trapPart (d : ℕ) (T : Trap p) (w : Spectrum p) (j : Fin p.n)
    (i : Fin p.mBar) (S : Finset (Fin p.tau)) :=
  ∑ k ∈ S, LDL.times 64 (slots d T j k i) (w (.inr k) j)

def scaledPart (d : ℕ) (I : Input p) (P : Profile p) (w : Spectrum p) (j : Fin p.n)
    (i : Fin p.mBar) (S : Finset (Fin p.mBar)) :=
  LDL.roundC 64 (trapPart d I.T w j i Finset.univ * SpectralSampler.cross P) +
    ∑ k ∈ S, LDL.times 64 (lowerQ d I P j i k) (w (.inl k) j)

/-- The full matrix formula agrees with stopping at the diagonal. -/
theorem through_diagonal (d : ℕ) (I : Input p) (P : Profile p) (w : Spectrum p)
    (j : Fin p.n) (i : Fin p.mBar) :
    applyQ d I P w (.inl i) j =
      scaledPart d I P w j i (Finset.univ.filter (fun k => k ≤ i)) := by
  simp only [applyQ,scaledPart,trapPart,add_right_inj]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk h
  have hl : i < k := lt_of_not_ge fun hz => h (Finset.mem_filter.mpr ⟨hk,hz⟩)
  simp [lower_zero d I P j hl,LDL.times,qzero]
  rfl

theorem lower_size (c : Scalars P s γ K L) (r : Cert d I s)
    (h : base P + K ≤ 162000000000000000) (j : Fin p.n) (i k : Fin p.mBar) :
    ‖lowerQ d I P j i k‖ ≤ 500000000 := by
  let x := unitVec i
  have hx : energy x = 1 := en_single _
  have hr : energy (upperMatrix d I P j *ᵥ x) ≤ base P + K := by
    have he := (abs_le.mp (up_nearQ c r j x)).2
    rw [hx] at he
    linarith [mul_nonneg c.coeff (en_pos (resp (p := p) (slots d I.T j) x))]
  apply le_of_sq_le_sq _ (by norm_num)
  have he := (en_component (upperMatrix d I P j *ᵥ x) k).trans (hr.trans h)
  exact (show ‖lowerQ d I P j i k‖^2 ≤ 162000000000000000 by
    simpa [x,unitVec,mulVec_single_one,Matrix.col_apply,upperMatrix] using he).trans (by norm_num)

def ApplyRange (d : ℕ) (I : Input p) (P : Profile p) (w : Spectrum p) :=
  ∀ j,
    (∀ i S, ‖trapPart d I.T w j i S‖ ≤ 6*10^11 ∧
      ‖trapPart d I.T w j i S‖*|SpectralSampler.cross P| < 2^63) ∧
    (∀ i S, ‖scaledPart d I P w j i S‖ < 2^63) ∧
    (∀ k, ‖w (.inr k) j‖*|bottomRoot P| < 2^63 ∧ ‖applyQ d I P w (.inr k) j‖ < 2^63)

theorem apply_range (c : Scalars P s γ K L) (r : Cert d I s)
    (hb : base P + K ≤ 162000000000000000) (hs : s^2 ≤ 22000^2)
    (hn : p.mBar ≤ 265) (hk : p.tau ≤ 30) (hx : |SpectralSampler.cross P| ≤ 14)
    (hy : |bottomRoot P| ≤ 500000000) (w : Spectrum p) (hw : ∀ i j, ‖w i j‖ ≤ 800000) :
    ApplyRange d I P w := by
  intro j
  have hh (i S) : ‖trapPart d I.T w j i S‖ ≤ 6*10^11 := by
    refine (prefix_bound (A := 22000) (B := 800000) (by norm_num) (by norm_num)
      (fun k => slots d I.T j k i) (fun k => w (.inr k) j)
      (fun k => slot_size r hs j k i) (fun k => hw _ _) S).trans ?_
    exact (mul_le_mul_of_nonneg_right (show (p.tau:ℝ) ≤ 30 by exact_mod_cast hk)
      (by unfold LDL.ulp;positivity)).trans (by norm_num [LDL.ulp])
  have hc (i S) := mul_le_mul (hh i S) hx (abs_nonneg _) (by norm_num)
  refine ⟨fun i S => ⟨hh i S,(hc i S).trans_lt (by norm_num)⟩,fun i S => ?_,fun k => ?_⟩
  · have he := prefix_bound (A := 500000000) (B := 800000) (by norm_num) (by norm_num)
      (lowerQ d I P j i) (fun k => w (.inl k) j) (lower_size c r hb j i) (fun _ => hw _ _) S
    have hu := he.trans (mul_le_mul_of_nonneg_right (show (p.mBar:ℝ) ≤ 265 by exact_mod_cast hn)
      (by unfold LDL.ulp;positivity))
    unfold scaledPart
    refine (norm_add_le _ _).trans_lt ((add_le_add (round_size _) hu).trans_lt ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (add_le_add (hc i Finset.univ) le_rfl) le_rfl).trans_lt
      (by norm_num [LDL.ulp])
  · have he := mul_le_mul (hw (.inr k) j) hy (abs_nonneg _) (by norm_num)
    refine ⟨he.trans_lt (by norm_num),(round_size _).trans_lt ?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add he le_rfl).trans_lt (by norm_num [LDL.ulp])

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

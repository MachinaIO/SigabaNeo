import PE.ExpLUT.Practical.Stability.Quarter

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Uniform pointwise coupling to one linear operator can lose much more than
the final fixed-point ulp. This does not give any lower bound on TV. -/
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}

open FixedPoint ConcreteSpectral
open scoped ComplexConjugate
variable (I : Input p) (P : Profile p) (k : Fin p.tau) (i : Fin p.n)

def spike (t : ℤ) : Seed p → ℤ := Pi.single (index (.inr k) i) t

theorem spike_good (t : ℤ) (ht : t.natAbs ≤ 2) : spike k i t ∈ good (Seed p) := by
  intro j
  simp only [spike, Pi.single_apply]
  split <;> norm_num [radius]; omega

theorem spike_white (hg : P.grid = 48) (hc : P.seedCut = radius) (hf : bits P = 64)
    (t : ℤ) (ht : t.natAbs ≤ 2) (j : Fin p.n) :
    white P (residues P (spike k i t)) (.inr k) j =
      LDL.roundC 64 (P.roots j i * (((t:ℝ)/2^48):ℂ)) := by
  unfold white SpectralSampler.embed
  simp_rw [decoded_input P hg hc (spike_good k i t ht), hf]
  rw [Finset.sum_eq_single i]
  · simp [input, realVec, spike, grid, div_eq_inv_mul]
  · intro l _ hl
    have h : index (p := p) (.inr k) l ≠ index (.inr k) i := by
      intro he
      exact hl (congrArg Prod.snd (finProdFinEquiv.injective he))
    simp [input, realVec, spike, h, LDL.roundC, quantize, decode, trunc]
    rfl
  · simp

def average (t : ℝ) := (∑ j, bottomTerm (P.roots j i) (bottomRoot P) t) / p.n

theorem spike_decode (hg : P.grid = 48) (hc : P.seedCut = radius) (hf : bits P = 64)
    (t : ℤ) (ht : t.natAbs ≤ 2) :
    decoded I P (spike k i t) (.inr k,i) = quantize 64 (average P i t) := by
  change quantize (bits P) ((∑ j, LDL.times (bits P) (conj (P.roots j i))
    (transformed I P (residues P (spike k i t)) (.inr k) j)).re / p.n) = _
  simp only [transformed, spike_white P k i hg hc hf t ht, hf, Complex.re_sum, average, bottomTerm, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]

theorem bottom_large (hf : bits P = 64)
    (hs : 1500000 ≤ (p.sigma:ℝ) ∧ (p.sigma:ℝ) ≤ 2^29)
    (hr : |(P.roundingStd:ℝ)| ≤ 5) (ht : |(P.gadgetStd:ℝ)| ≤ 20000) :
    1000000 ≤ bottomRoot P := by
  have h₁ := abs_le.mp (square_error P hf (s := p.sigma) (abs_le.mpr ⟨by linarith,hs.2⟩))
  have h₂ := abs_le.mp (square_error P hf (hr.trans (by norm_num)))
  have h₃ := abs_le.mp (square_error P hf (ht.trans (by norm_num)))
  have hb : 1000001^2 ≤ bottom P := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hr 2
    have g := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h g
    unfold bottom base
    linarith [pow_le_pow_left₀ (by norm_num) hs.1 2]
  have he := root_error (bits P) (show 0 ≤ bottom P by linarith)
  rw [hf] at he
  unfold bottomRoot
  rw [hf]
  linarith [(abs_le.mp he).1, Real.le_sqrt_of_sq_le hb]

private theorem component_sq {α : Type} [Fintype α] (v : α → ℝ) (a : α) :
    v a ^2 ≤ v ⬝ᵥ v := by
  rw [sq]
  exact Finset.single_le_sum (f := fun b => v b * v b) (fun b _ => mul_self_nonneg _) (Finset.mem_univ a)

include k in
theorem tiny_impossible {u : Accuracy} (hu : u.c ≤ 1/2^47) (hg : P.grid = 48) (hc : P.seedCut = radius) (hf : bits P = 64)
    (hr : 1000000 ≤ bottomRoot P)
    (hb : ∀ j, Band (P.roots j i).re ∧ Band (P.roots j i).im)
    (C : Transform p) : ¬ErrorBound u I P C := by
  intro h
  have hn : 0 < (p.n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have ha : 900000 * LDL.ulp 64 ≤ average P i 2 - 2 * average P i 1 := by
    unfold average
    rw [← mul_div_assoc, ← sub_div, le_div_iff₀ hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have ht := Finset.sum_le_sum (s := Finset.univ)
      fun j _ => term_defect _ _ (hb j) hr
    simpa [mul_comm] using ht
  let x t := (C *ᵥ realVec (spike k i t)) (.inr k,i)
  have he (t : ℤ) (ht : t.natAbs ≤ 2) : |average P i t - x t| ≤ 190001 * LDL.ulp 64 := by
    have hh := h _ (spike_good k i t ht)
    let v := decoded I P (spike k i t) - C *ᵥ realVec (spike k i t)
    have hs : v (.inr k,i)^2 ≤ 2*u.c^2 := (component_sq v (.inr k,i)).trans hh
    unfold v at hs
    rw [Pi.sub_apply, spike_decode I P k i hg hc hf t ht] at hs
    refine (abs_sub_le _ (quantize 64 (average P i t)) _).trans ?_
    rw [abs_sub_comm]
    have hu : |quantize 64 (average P i t) - x t| ≤ 190000 * LDL.ulp 64 := by
      apply le_of_sq_le_sq _ (by unfold LDL.ulp; positivity)
      rw [sq_abs]
      refine hs.trans ?_
      have hh' := pow_le_pow_left₀ (positive u).le hu 2
      unfold LDL.ulp
      linarith
    unfold LDL.ulp at hu ⊢
    linarith only [hu, quantize_error 64 (average P i t)]
  have hx : x 2 = 2*x 1 := by
    have eq : realVec (spike k i 2) = (2:ℝ) • realVec (spike k i 1) := by
      funext j
      simp only [realVec, spike, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      split <;> norm_num
    unfold x
    rw [eq, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have h₁ := he 1 (by decide)
  have h₂ := he 2 (by decide)
  rw [Int.cast_one] at h₁
  rw [Int.cast_ofNat] at h₂
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2, show 0 < LDL.ulp 64 by unfold LDL.ulp; positivity]

end
end AdvancedEncryption.ExpLUT.Practical.Stability

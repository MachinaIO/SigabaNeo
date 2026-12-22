import PE.ExpLUT.Practical.Strict.Score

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

theorem thin_trace {A : Matrix ι κ ℝ} {b g D r : ℝ}
    (hp : (cov A b g).PosDef) (hf : Floor (cov A b g) N)
    (ho : ∀ y, ((Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y)) ≤ r * (y ⬝ᵥ y)) (hr : 0 ≤ r) (hb : 0 < b) (hg : 0 ≤ g)
    (hd : (N:ℝ)^2 * Fintype.card ι + g * (Fintype.card κ * r) ≤ b * D) :
    (N:ℝ)^2 * ((cov A b g)⁻¹).trace ≤ D := by
  let M := cov A b g
  let v (j : κ) := fun i => A i j
  have hcol (j : κ) : v j ⬝ᵥ v j ≤ r := by
    have h₁ := ho (v j)
    have h₂ : ((Aᵀ *ᵥ v j) j)^2 ≤ (Aᵀ *ᵥ v j) ⬝ᵥ (Aᵀ *ᵥ v j) := by
      simp only [sq,dotProduct]
      exact Finset.single_le_sum (f := fun i => _ * _) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ j)
    have he : (Aᵀ *ᵥ v j) j = v j ⬝ᵥ v j := rfl
    rw [he] at h₂
    nlinarith
  have hdiag (j : κ) : (N:ℝ)^2 * (Aᵀ * (M⁻¹ * A)) j j ≤ r := by
    have he : (Aᵀ * (M⁻¹ * A)) j j = quad M⁻¹ (v j) := by
      simp [Matrix.mul_apply,quad,v,mulVec,dotProduct]
    rw [he]
    exact (inverse_bound hp hf (v j)).trans (hcol j)
  have htr : (N:ℝ)^2 * trace (Aᵀ * (M⁻¹ * A)) ≤ Fintype.card κ * r := by
    simpa only [trace,diag_apply,Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) fun j _ => hdiag j
  have he := congrArg Matrix.trace (nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hp.isUnit))
  change trace (M⁻¹ * (b • (1 : Matrix ι ι ℝ) - g • (A*Aᵀ))) = _ at he
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,trace_sub,
    trace_smul,trace_smul,trace_one,trace_mul_cycle',smul_eq_mul,smul_eq_mul] at he
  apply (mul_le_mul_iff_right₀ hb).mp
  change b*((N:ℝ)^2 * (M⁻¹).trace) ≤ _
  linarith only [hd,mul_le_mul_of_nonneg_left htr hg,congrArg (fun t => (N:ℝ)^2*t) he]

theorem trace_transfer (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N)
    (h : Nearby u Q R N) (hu : u.d ≤ 1/1001) :
    0.999 * (Q⁻¹).trace ≤ (R⁻¹).trace := by
  have he (i : ι) := precision_lower hr hp hf h.symm hu (Pi.single i 1)
  simp only [unit_quad] at he
  simpa only [trace,diag_apply,Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) fun i _ => he i

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict

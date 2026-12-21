import PE.ExpLUT.Practical.FastTransform.Loop
import PE.ExpLUT.Practical.FastTransform.Bridge

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable {e : ℝ}

def exactForward (p : Params) (d : ℕ) (x : CV p.n) (j : Fin p.n) :=
  ∑ i, idealRoots p d j i * x i

def exactInverse (p : Params) (d : ℕ) (x : CV p.n) (i : Fin p.n) :=
  adj (p := p) (idealRoots p d) x i / (p.n:ℂ)

theorem exact_roundtrip (a : Plan p d e) (x : CV p.n) (i : Fin p.n) :
    exactInverse p d (exactForward p d x) i = x i := by
  have hn : (p.n:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  simp only [exactInverse,adj,exactForward,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,Source.orthogonal a.size,ite_mul,zero_mul]
  simp [hn,mul_comm]

theorem loop_forward_error (a : Plan p d e) (x : Fin p.n → WordC) (j : Fin p.n) :
    ‖unpackRow (loopTransform d false x) j - exactForward p d (unpackRow x) j‖ ≤
      forwardLoss d + fe d e * ∑ i, ‖unpackRow x i‖ := by
  rw [loop_forward a.length,raw_forward]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (forward_round a (unpackRow x) j) ?_)
  rw [exactForward,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (a.forward j i) (norm_nonneg _)

theorem loop_inverse_error (a : Plan p d e) (x : Fin p.n → WordC) (i : Fin p.n) :
    ‖unpackRow (loopTransform d true x) i - exactInverse p d (unpackRow x) i‖ ≤
      (2*LDL.ulp 64 + lastLoss d / p.n) + (fe d e * ∑ j, ‖unpackRow x j‖) / p.n := by
  rw [loop_inverse a.length,raw_inverse]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (inverse_round a (unpackRow x) i) ?_)
  rw [exactInverse,← sub_div,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [adj,adj,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_mul,norm_mul,← map_sub,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (a.inverse j i) (norm_nonneg _)

/-- No assumption of exact invertibility. The two terms account separately
for the error of each pass at its own input. -/
theorem loop_roundtrip (a : Plan p d e) (x : Fin p.n → WordC) (i : Fin p.n) :
    let y := loopTransform d false x
    ‖unpackRow (loopTransform d true y) i - unpackRow x i‖ ≤
      ((2*LDL.ulp 64 + lastLoss d / p.n) + (fe d e * ∑ j, ‖unpackRow y j‖) / p.n) +
      (forwardLoss d + fe d e * ∑ j, ‖unpackRow x j‖) := by
  intro y
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (loop_inverse_error a y i) ?_)
  conv_lhs => rhs; rw [← exact_roundtrip a (unpackRow x) i]
  rw [exactInverse,exactInverse,← sub_div,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt i.isLt),adj,adj,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => loop_forward_error a x j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [mul_comm _ (p.n:ℝ)]
  simpa only [← mul_sub,norm_mul,Complex.norm_conj,show ∀ j, ‖idealRoots p d j i‖ = 1 from
    fun j => by simp [idealRoots,norm_pow,unit_root],one_mul,y] using h

def PassErrors (p : Params) (d : ℕ) (u v r : ℝ) := ∀ x : Fin p.n → WordC, ∀ i : Fin p.n,
  ‖unpackRow (loopTransform d false x) i - exactForward p d (unpackRow x) i‖ ≤
    u + r * ∑ j, ‖unpackRow x j‖ ∧
  ‖unpackRow (loopTransform d true x) i - exactInverse p d (unpackRow x) i‖ ≤
    v + (r * ∑ j, ‖unpackRow x j‖) / p.n

theorem pass_errors (a : Plan p d e) {u v r : ℝ} (hf : forwardLoss d ≤ u)
    (hi : 2*LDL.ulp 64 + lastLoss d / p.n ≤ v) (hr : fe d e ≤ r) : PassErrors p d u v r := by
  intro x i
  have hm := mul_le_mul_of_nonneg_right hr (show 0 ≤ ∑ j, ‖unpackRow x j‖ by positivity)
  exact ⟨(loop_forward_error a x i).trans (add_le_add hf hm),
    (loop_inverse_error a x i).trans (add_le_add hi (div_le_div_of_nonneg_right hm (by positivity)))⟩

theorem small_pass : PassErrors small 3 (674/10^20) (326/10^21) (201/10^19) := by
  apply pass_errors small_plan <;> norm_num [forwardLoss,lastLoss,loss,LDL.ulp,fe,small]

theorem noisy_pass : PassErrors smallNoisy 3 (674/10^20) (326/10^21) (201/10^19) := by
  apply pass_errors noisy_plan <;> norm_num [forwardLoss,lastLoss,loss,LDL.ulp,fe,smallNoisy,small]

theorem calendar_pass : PassErrors calendar 14 (1432/10^17) (328/10^21) (2357/10^15) := by
  apply pass_errors calendar_plan <;> norm_num [forwardLoss,lastLoss,loss,LDL.ulp,fe,calendar]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

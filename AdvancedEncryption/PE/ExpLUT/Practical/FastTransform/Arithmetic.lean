import PE.ExpLUT.Practical.FastTransform.Path

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable {w : Twiddle} {e : ℝ} {q : ℂ}

theorem select_bound (j b : ℕ) (x y X Y : ℂ) :
    ‖select j b x y - select j b X Y‖ ≤ ‖x-X‖ + ‖y-Y‖ := by
  unfold select
  split
  · rw [add_sub_add_comm];exact norm_add_le _ _
  · rw [sub_sub_sub_comm];exact norm_sub_le _ _

def loss (d : ℕ) (r : ℝ) := (r+4*LDL.ulp 64)*(2.001:ℝ)^d - 4*LDL.ulp 64

theorem round_bound (h : Accurate w e d q) (hq : ‖q‖ = 1) (he : e ≤ 1/1000)
    {x X : RowData} {r : ℝ} (hx : ∀ i < 2^d, ‖x i-X i‖ ≤ r)
    (j : ℕ) : ‖radix w d x j - linear w d X j‖ ≤ loss d r := by
  induction d generalizing q j x X with
  | zero => simpa [radix,linear,path,loss] using hx 0 (by decide)
  | succ d ih =>
    have hi := Nat.mod_lt j (show 0 < 2^d by positivity)
    have ht := phase_norm h hq he hi
    rw [Accurate] at h
    have h₁ := ih h.2.2 (by simp [norm_pow,hq]) (x := fun i => x (2*i)) (X := fun i => X (2*i))
      (fun i hi => hx _ (by rw [pow_succ];omega)) (j%2^d)
    have h₂ := ih h.2.2 (by simp [norm_pow,hq]) (x := fun i => x (2*i+1)) (X := fun i => X (2*i+1))
      (fun i hi => hx _ (by rw [pow_succ];omega)) (j%2^d)
    rw [radix,linear_step]
    refine (select_bound _ _ _ _ _ _).trans (le_trans (add_le_add h₁
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (times_err 64 _ _) (show _ ≤ loss d r * 1.001 from ?_)))) ?_)
    · rw [← sub_mul,norm_mul]
      exact mul_le_mul h₂ ht (norm_nonneg _) (le_trans (norm_nonneg _) h₂)
    · unfold loss; rw [pow_succ];linarith [show 0 ≤ LDL.ulp 64 by unfold LDL.ulp;positivity]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

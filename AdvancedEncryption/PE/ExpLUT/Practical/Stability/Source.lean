import PE.ExpLUT.Practical.Stability.Online

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Propagate online arithmetic errors through both branches and the inverse.
All allowance terms depend only on offline data. -/
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}

open scoped ComplexConjugate
variable (I : Input p) (P : Profile p)

def mulLoss (a : ℂ) := 4 * LDL.ulp (bits P) + ‖a‖ * whiteLoss P

private theorem accumulate {n : ℕ} (a w v : Fin n → ℂ)
    (h : ∀ i, ‖w i - v i‖ ≤ whiteLoss P) :
    ‖(∑ i, LDL.times (bits P) (a i) (w i)) - ∑ i, a i * v i‖ ≤ ∑ i, mulLoss P (a i) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a i * w i) _).trans
    (add_le_add (times_err _ _ _) ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

private theorem scale_err (x y r : ℂ) {e : ℝ} (h : ‖x-y‖ ≤ e) :
    ‖LDL.roundC (bits P) (x*r) - y*r‖ ≤ 2 * LDL.ulp (bits P) + e * ‖r‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x*r) _).trans (add_le_add (round_err _ _) ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

def blockLoss (a : SpectralSampler.Row p) (j : Fin p.n) : ℝ :=
  match a with
  | .inr _ => 2 * LDL.ulp (bits P) + whiteLoss P * ‖(bottomRoot P:ℂ)‖
  | .inl i => 2 * LDL.ulp (bits P) + (∑ k, mulLoss P (block I P j k i)) *
      ‖(SpectralSampler.cross P:ℂ)‖ + ∑ k, mulLoss P (coeff I P j i k)

theorem blocks_err (hg : P.grid = 48) (hc : P.seedCut = radius)
    {z : Seed p → ℤ} (hz : z ∈ good (Seed p)) (a : SpectralSampler.Row p) (j : Fin p.n) :
    ‖transformed I P (residues P z) a j - blocks I P (forward P (input z)) a j‖ ≤
      blockLoss I P a j := by
  have hw (k) := forward_err P hg hc hz k j
  cases a with
  | inr k => exact scale_err P _ _ (bottomRoot P) (hw (.inr k))
  | inl i =>
    simp only [transformed, blocks, LinearMap.coe_mk, AddHom.coe_mk, blockLoss,
      add_sub_add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact scale_err P _ _ (SpectralSampler.cross P)
        (accumulate P (fun k => block I P j k i) _ _ (fun k => hw (.inr k)))
    · exact accumulate P (coeff I P j i) _ _ (fun k => hw (.inl k))

def componentLoss (i : Coordinate p) :=
  LDL.ulp (bits P) + (∑ j, (4 * LDL.ulp (bits P) +
    ‖P.roots j i.2‖ * blockLoss I P i.1 j)) / p.n

theorem component_err (hg : P.grid = 48) (hc : P.seedCut = radius)
    {z : Seed p → ℤ} (hz : z ∈ good (Seed p)) (i : Coordinate p) :
    |decoded I P z i - (perUnit (matrix I P) *ᵥ realVec z) i| ≤ componentLoss I P i := by
  let y := transformed I P (residues P z) i.1
  let w := blocks I P (forward P (input z)) i.1
  let r j := conj (P.roots j i.2)
  let a := ∑ j, LDL.times (bits P) (r j) (y j)
  let b := ∑ j, r j * w j
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast (Nat.zero_le i.2.val).trans_lt i.2.isLt
  rw [perUnit_apply]
  change |FixedPoint.quantize (bits P) (a.re / p.n) - b.re / p.n| ≤ _
  refine (abs_sub_le _ (a.re / p.n) _).trans (add_le_add (FixedPoint.quantize_error _ _) ?_)
  rw [← sub_div, abs_div, abs_of_pos hn, ← Complex.sub_re]
  apply div_le_div_of_nonneg_right _ hn.le
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold a b
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (r j * y j) _).trans
    (add_le_add (times_err _ _ _) ?_)
  rw [← mul_sub, norm_mul, show ‖r j‖ = ‖P.roots j i.2‖ from Complex.norm_conj _]
  exact mul_le_mul_of_nonneg_left (blocks_err I P hg hc hz _ _) (norm_nonneg _)

theorem center_source {u : Accuracy} (hg : P.grid = 48) (hc : P.seedCut = radius)
    (h : ∑ i, (componentLoss I P i)^2 ≤ 2*u.c^2) :
    ErrorBound u I P (perUnit (matrix I P)) := by
  intro z hz
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i _
  have e := pow_le_pow_left₀ (abs_nonneg _) (component_err I P hg hc hz i) 2
  rw [sq_abs, sq] at e
  exact e

end
end AdvancedEncryption.ExpLUT.Practical.Stability

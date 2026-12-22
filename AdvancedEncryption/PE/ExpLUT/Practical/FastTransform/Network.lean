import PE.ExpLUT.Practical.FastTransform.Relative

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {z : ℂ} {r : RowData} {e t : ℝ}

/-- The two placements of the negacyclic twist. -/
def preTw (b : Bool) (x r : RowData) (i : ℕ) := x i * if b then r i else 1
def postTw (b : Bool) (x r : RowData) (i : ℕ) := x i * if b then 1 else r i

def network (n d : ℕ) (b : Bool) (r x : RowData) :=
  postTw b (linear (tw n r) d (preTw b x r)) r

theorem pure_fits (a : Fits n r z e) : Fits n (fun i => z^i) z 0 :=
  ⟨a.1,a.2.1,by simp⟩

theorem relative (a : Fits n r z e) (hn : n = 2^d) (hd : d ≤ 15)
    (he : 0 < e) (ht : e ≤ 1/1000) (b : Bool) (x : RowData) :
    ls d (network n d b r x - network n d b (fun i => z^i) x) ≤
      (1.001*dev d e + e)^2*(2^d*ls d x) := by
  let R := fun i : ℕ => z^i
  let u := linear (tw n r) d (preTw b x r)
  let U := linear (tw n R) d (preTw b x R)
  have hq : ‖z^2‖ = 1 := by simp [norm_pow,a.2.1]
  have hi : ls d (preTw b x R) = ls d x := by
    exact Finset.sum_congr rfl fun i _ => by cases b <;> simp [preTw,R,norm_pow,a.2.1]
  have h₀ (i : ℕ) (h : i < 2^d) :
      ‖preTw b x r i - preTw b x R i‖ ≤ e*‖preTw b x R i‖ := by
    cases b
    · simp [preTw];positivity
    · simp only [preTw,ite_true,R,← mul_sub,norm_mul,norm_pow,a.2.1,one_pow,mul_one]
      rw [mul_comm e]
      exact mul_le_mul_of_nonneg_left (a.2.2 _ (by rw [hn]; exact h)) (norm_nonneg _)
  have h₁ : ls d (u-U) ≤ (dev d e)^2*(2^d*ls d x) := by
    rw [← hi]
    exact ls_relative (a.full hn) ((pure_fits a).full hn) hq he ht hd _ _ h₀
  have h₂ : ls d U = 2^d*ls d x := by
    unfold U R
    rw [ls_exact ((pure_fits a).full hn) hq,hi]
  rw [show network n d b r x - network n d b R x =
      postTw b (u-U) r + (postTw b U r - postTw b U R) by
        funext i;unfold network
        change postTw b u r i - postTw b U R i = _
        simp only [Pi.add_apply,postTw,Pi.sub_apply]
        ring]
  apply ls_plus (by unfold dev;positivity) he
  · rw [mul_pow,mul_assoc]
    refine le_trans (ls_scaled ?_) (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
    intro i h
    unfold postTw
    rw [norm_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    split
    · norm_num
    · exact a.norm ht (by rw [hn]; exact h)
  · rw [← h₂]
    apply ls_scaled
    intro i h
    simp only [Pi.sub_apply,postTw,← mul_sub,norm_mul]
    rw [mul_comm e]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    split
    · simpa using he.le
    · exact a.2.2 _ (by rw [hn]; exact h)

theorem pure_path (a : Fits n r z e) (hn : n = 2^d) (j i : Fin n) :
    path (tw n (fun i => z^i)) d j i = ((z^2)^j.val)^i.val := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa only [mul_zero] using path_bound ((pure_fits a).full hn)
    (by simp [norm_pow,a.2.1]) le_rfl (by norm_num) (show j.val < 2^d by rw [← hn];exact j.isLt) (show i.val < 2^d by rw [← hn];exact i.isLt)

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

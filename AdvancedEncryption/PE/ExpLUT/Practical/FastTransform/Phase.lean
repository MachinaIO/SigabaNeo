import PE.ExpLUT.Practical.FastTransform.Aligned
import PE.ExpLUT.Practical.FastTransform.Spectral

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {z c : ℂ} {r : RowData} {e : ℝ}

def phaseError := (134/10^14 : ℝ)

theorem aligned_network (a : Fits n r z e) (h : Aligned n r z c)
    (hn : n = 2^15) (ht : e ≤ 1/1000) (b : Bool) (x : RowData) :
    ls 15 (network n 15 b r x - c^16 • network n 15 b (fun i => z^i) x) ≤
      phaseError^2*((2:ℝ)^15*ls 15 x) := by
  let R := fun i : ℕ => z^i
  let u := linear (tw n r) 15 (preTw b x r)
  let U := linear (tw n R) 15 (preTw b x R)
  have hq : ‖z^2‖ = 1 := by simp [norm_pow,a.2.1]
  have hi : ls 15 (preTw b x R) = ls 15 x := by
    exact Finset.sum_congr rfl fun i _ => by cases b <;> simp [preTw,R,norm_pow,a.2.1]
  let g := if b then c else (1:ℂ)
  have hg : ‖g‖ = 1 := by unfold g;split;exact h.unit;exact norm_one
  have h₀ (i : ℕ) (h' : i < 2^15) :
      ‖preTw b x r i - g*preTw b x R i‖ ≤ (1:ℝ)*driftUnit*‖preTw b x R i‖ := by
    cases b
    · simp [preTw,g,driftUnit]
    · simp only [preTw,ite_true,R,g,mul_left_comm c (x i),← mul_sub,norm_mul,norm_pow,
        a.2.1,one_pow,mul_one,one_mul]
      rw [mul_comm driftUnit]
      exact mul_le_mul_of_nonneg_left (h.angle _ (by rw [hn];exact h')) (norm_nonneg _)
  have h₁ : ls 15 (u-(c^15*g) • U) ≤ (charge 15 1)^2*((2:ℝ)^15*ls 15 x) := by
    rw [← hi]
    exact ls_aligned (h.net hn) h.unit h.near ((pure_fits a).full hn) hq le_rfl
      hg one_pos le_rfl _ _ h₀
  have h₂ : ls 15 U = (2:ℝ)^15*ls 15 x := by
    unfold U R;rw [ls_exact ((pure_fits a).full hn) hq,hi]
  cases b
  · let l : RowData := fun i => c^15 * U i * (r i-c*R i)
    have he : network n 15 false r x - c^16 • network n 15 false R x =
        postTw false (u-(c^15*g) • U) r + l := by
      funext i
      change u i * r i - c^16*(U i * R i) = _
      simp only [postTw,l,g,Bool.false_eq_true,ite_false,Pi.add_apply,Pi.sub_apply,
        Pi.smul_apply,smul_eq_mul];ring
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (1.001*charge 15 1+driftUnit)^2 ≤ phaseError^2 by
        norm_num [charge,phaseError,driftUnit]) (mul_nonneg (by positivity) (ls_zero _)))
    apply ls_plus (by norm_num [charge,driftUnit]) (by norm_num [driftUnit])
    · rw [mul_pow,mul_assoc]
      refine le_trans (ls_scaled ?_) (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
      intro i hi
      simp only [postTw,Bool.false_eq_true,ite_false,norm_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (a.norm ht (by rw [hn];exact hi)) (norm_nonneg _)
    · rw [← h₂]
      apply ls_scaled
      intro i hi
      unfold l
      rw [norm_mul,norm_mul,norm_pow,h.unit,one_pow,one_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (h.angle _ (by rw [hn];exact hi)) (norm_nonneg _)
  · have he : network n 15 true r x - c^16 • network n 15 true R x = u-(c^15*g) • U := by
      funext i
      change u i*1 - c^16*(U i*1) = _
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,g,ite_true,mul_one,pow_succ c 15]
    rw [he]
    exact h₁.trans (mul_le_mul_of_nonneg_right (by norm_num [charge,phaseError,driftUnit])
      (mul_nonneg (by positivity) (ls_zero _)))

theorem aligned_spectral {M : Fin n → CV n} (b : Bool) (a : Fits n r z e)
    (h : Aligned n r z c) (hn : n = 2^15) (ht : e ≤ 1/1000)
    (hr : ∀ x j, action M x j = network n 15 b r (readRow x) j -
      c^16*network n 15 b (fun i => z^i) (readRow x) j) : Spectral M phaseError := by
  intro x
  have hx := aligned_network a h hn ht b (readRow x)
  rw [ls_fin _ hn,ls_fin _ hn,show (2:ℝ)^15 = n by exact_mod_cast hn.symm] at hx
  simp only [read_fin,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hx
  rw [show action M x = _ from funext (hr x)]
  exact hx

def rot := orient^16

theorem rot_unit : ‖rot‖ = 1 := by rw [rot,norm_pow,orient_norm,one_pow]

theorem rot_gap : ‖rot-1‖ ≤ 2/10^12 := by
  have h (d : ℕ) : ‖orient^d-1‖ ≤ d*driftUnit := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ,show orient^d*orient-1=(orient^d-1)*orient+(orient-1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,orient_norm,mul_one,norm_sub_rev orient]
      push_cast
      linarith [orient_gap]
  exact (h 16).trans (by norm_num [driftUnit])

theorem aligned_forward (a : Plan p 14 (147/10^15)) :
    Spectral (F p 14 - rot • idealRoots p 14) phaseError := by
  apply aligned_spectral true a.fit (aligned14 a) a.length a.tiny
  intro x j
  simp only [action,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,network,postTw,preTw,ite_true,mul_one,
    lin_sum _ _ _ a.length,read_fin,pure_path a.fit a.length,F,factor_root a.size,
    Finset.mul_sum,← Finset.sum_sub_distrib,rot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_right_comm _ i.val j.val];ring

theorem aligned_inverse (a : Plan p 14 (147/10^15)) :
    Spectral (S p 14 - rot • idealRoots p 14) phaseError := by
  suffices h : Spectral (Source.dual (S p 14 - rot • idealRoots p 14)) phaseError by
    have hh (R : Fin p.n → CV p.n) : Source.dual (Source.dual R) = R := by
      funext i j;simp [Source.dual]
    simpa only [hh] using h.dual
  apply aligned_spectral false a.fit.star (aligned14 a).star a.length a.tiny
  intro x j
  simp only [action,Source.dual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,network,postTw,preTw,
    Bool.false_eq_true,ite_false,mul_one,lin_sum _ _ _ a.length,read_fin,pure_path a.fit.star a.length,
    S,factor_root a.size,map_sub,map_mul,map_pow,starRingEnd_self_apply,rot,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,starRow]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

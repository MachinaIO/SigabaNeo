import PE.ExpLUT.Practical.FastTransform.Phase

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {w W : Twiddle} {c z : ℂ} {r : RowData}

theorem radial_product {x : RowData} {R : RowData}
    (h : ∀ i < 2^d, |‖R i‖^2-1| ≤ radial) :
    |ls d (fun i => x i * R i)-ls d x| ≤ radial * ls d x := by
  unfold ls
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul,mul_pow,mul_comm (‖x i‖^2),← sub_one_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖x i‖)]
  exact mul_le_mul_of_nonneg_right (h i (Finset.mem_range.mp hi)) (sq_nonneg _)

theorem radial_step {x y b : ℝ} (h : |x-y| ≤ radial*y)
    (h' : |y-b| ≤ ((1+radial)^d-1)*b) : |x-b| ≤ ((1+radial)^(d+1)-1)*b := by
  have hr : 0 ≤ radial := by norm_num [radial]
  refine (abs_sub_le x y b).trans ((add_le_add h h').trans ?_)
  rw [pow_succ (1+radial)]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h').2 hr]

theorem ls_radial (h : AlignedNet d w W c) (x : RowData) :
    |ls d (linear w d x)-2^d * ls d x| ≤ ((1+radial)^d-1)*(2^d*ls d x) := by
  induction d generalizing x with
  | zero => simp [ls,linear,path]
  | succ d ih =>
    have hn : AlignedNet d w W c := fun k hk => h k (by omega)
    have he := ih hn (ev x)
    have ho := ih hn (od x)
    have hr : |ls d (fun i => linear w d (od x) i * w d i)-ls d (linear w d (od x))| ≤
        radial * ls d (linear w d (od x)) :=
      radial_product (fun i hi => (h d (Nat.lt_succ_self _) i hi).2)
    rw [decompose,ls_join,ls_split x,pow_succ (2:ℝ) d]
    have hi : (1+radial)^d ≤ (1+radial)^(d+1) :=
      pow_le_pow_right₀ (by norm_num [radial]) (by omega)
    have hi' := mul_le_mul_of_nonneg_right hi
      (mul_nonneg (show 0 ≤ (2:ℝ)^d by positivity) (ls_zero (d := d) (ev x)))
    have ha := radial_step hr ho
    rw [abs_le] at ha he ⊢
    constructor <;> linarith only [hi',ha,he]

def radialError := (155/10^15 : ℝ)

theorem network_radial (a : Aligned n r z c) (hn : n = 2^15)
    (b : Bool) (x : RowData) :
    |ls 15 (network n 15 b r x)-(2:ℝ)^15 * ls 15 x| ≤
      radialError*((2:ℝ)^15*ls 15 x) := by
  have h : ∀ i < 2^15, |‖r i‖^2-1| ≤ radial := by rw [← hn]; exact a.radius
  have hs := ls_radial (a.net hn)
  have he : (1+radial)^16-1 ≤ radialError := by norm_num [radial,radialError]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (mul_nonneg (by positivity) (ls_zero _)))
  cases b
  · rw [network,show preTw false x r = x by funext i; simp [preTw]]
    exact radial_step (d := 15) (radial_product (x := linear (tw n r) 15 x) h) (hs x)
  · rw [network,show ∀ y, postTw true y r = y by intro y;funext i;simp [postTw],
      show preTw true x r = fun i => x i*r i by rfl]
    have hh := hs (fun i => x i*r i)
    have hh' : |(2:ℝ)^15 * ls 15 (fun i => x i*r i) - (2:ℝ)^15 * ls 15 x| ≤
        radial*((2:ℝ)^15*ls 15 x) := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)^15),mul_left_comm radial]
      exact mul_le_mul_of_nonneg_left (radial_product h) (by positivity)
    refine (abs_sub_le _ _ _).trans ((add_le_add hh hh').trans ?_)
    have h₁ : 0 ≤ (1+radial)^15-1 := by norm_num [radial]
    rw [show (1+radial)^16=(1+radial)^15*(1+radial) from pow_succ _ _]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hh').2 h₁]

def Radial (M : Fin n → CV n) := ∀ x,
  |energy (action M x) - n*energy x| ≤ radialError*(n*energy x)

theorem radial_net {M : Fin n → CV n} (b : Bool) (h : Aligned n r z c) (hn : n = 2^15)
    (he : ∀ x j, action M x j = network n 15 b r (readRow x) j) :
    Radial M := by
  intro x
  have hh := network_radial h hn b (readRow x)
  rw [ls_fin _ hn,ls_fin _ hn,show (2:ℝ)^15 = n by exact_mod_cast hn.symm] at hh
  simpa only [energy,he,read_fin] using hh

theorem forward_radial (a : Plan p 14 (147/10^15)) : Radial (F p 14) := by
  apply radial_net true (aligned14 a) a.length
  intro x j
  simp only [action,network,postTw,preTw,ite_true,mul_one,lin_sum _ _ _ a.length,read_fin,F]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inverse_radial (a : Plan p 14 (147/10^15)) : Radial (Source.dual (S p 14)) := by
  apply radial_net false (aligned14 a).star a.length
  intro x j
  simp only [action,network,postTw,preTw,Bool.false_eq_true,ite_false,mul_one,
    lin_sum _ _ _ a.length,read_fin,Source.dual,S,starRingEnd_self_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

import PE.ExpLUT.Practical.FastTransform.Online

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

def ls (d : ℕ) (x : RowData) := ∑ i ∈ Finset.range (2^d), ‖x i‖^2

def join (d : ℕ) (x y : RowData) (j : ℕ) :=
  select j (2^d) (x (j%2^d)) (y (j%2^d))

theorem pair_norm (x y : ℂ) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]
  ring

theorem ls_join (x y : RowData) : ls (d+1) (join d x y) = 2*ls d x + 2*ls d y := by
  unfold ls
  rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  simp only [join,select,ite_eq_left h,ite_eq_right (show ¬ 2^d+i < 2^d by omega),Nat.mod_eq_of_lt h,
    Nat.add_mod_left,pair_norm]

theorem ls_sub (x y u v : RowData) :
    ls (d+1) (join d x y - join d u v) = 2*ls d (x-u) + 2*ls d (y-v) := by
  rw [← ls_join]
  congr 1; funext j
  simp only [join,select,Pi.sub_apply]
  split
  · exact add_sub_add_comm _ _ _ _
  · exact sub_sub_sub_comm _ _ _ _

theorem ls_zero (x : RowData) : 0 ≤ ls d x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ls_scaled {x y : RowData} {a : ℝ}
    (h : ∀ i < 2^d, ‖x i‖ ≤ a * ‖y i‖) : ls d x ≤ a^2*ls d y := by
  rw [ls,ls,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i (Finset.mem_range.mp hi)) _

theorem ls_upper {x : RowData} {a : ℝ} (h : ∀ i < 2^d, ‖x i‖ ≤ a) :
    ls d x ≤ (2:ℝ)^d * a^2 := by
  refine (Finset.sum_le_sum (s := Finset.range (2^d)) fun i hi =>
    pow_le_pow_left₀ (norm_nonneg _) (h i (Finset.mem_range.mp hi)) 2).trans ?_
  simp

theorem ls_plus {x y : RowData} {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : ls d x ≤ a^2*R) (hy : ls d y ≤ b^2*R) : ls d (x+y) ≤ (a+b)^2*R := by
  apply (mul_le_mul_iff_right₀ (show 0 < a*b by positivity)).mp
  have h : a*b*ls d (x+y) ≤ b*(a+b)*ls d x + a*(a+b)*ls d y := by
    unfold ls
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
      (by positivity : 0 ≤ a*b)).trans ?_
    linarith only [sq_nonneg (b*‖x i‖-a*‖y i‖)]
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ b*(a+b)))
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ a*(a+b)))).trans_eq (by ring))

theorem times_tight (x y : ℂ) : ‖LDL.times 64 x y - x*y‖ ≤ 2.83*LDL.ulp 64 := by
  have he (a b : ℝ) : |quantize 64 a - a| + |quantize 64 b - b| ≤ 2 * LDL.ulp 64 := by
    rw [two_mul]
    exact add_le_add (quantize_error _ _) (quantize_error _ _)
  let z := LDL.times 64 x y - x*y
  have hr : |z.re| ≤ 2*LDL.ulp 64 := by
    simp only [z,LDL.times,Complex.sub_re,Complex.mul_re,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (he _ _)
  have hi : |z.im| ≤ 2*LDL.ulp 64 := by
    simp only [z,LDL.times,Complex.sub_im,Complex.mul_im]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (he _ _)
  apply le_of_sq_le_sq _ (by unfold LDL.ulp;positivity)
  change ‖z‖^2 ≤ _
  rw [Complex.sq_norm,Complex.normSq_apply,← sq z.re,← sq z.im,← sq_abs,← sq_abs z.im]
  exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hr 2)
    (pow_le_pow_left₀ (abs_nonneg _) hi 2)).trans (by norm_num [LDL.ulp])

theorem twist_tight (x : ℝ) (y : ℂ) : ‖LDL.times 64 x y - x*y‖ ≤ 1.415*LDL.ulp 64 := by
  have h : LDL.times 64 x y = LDL.roundC 64 (x*y) := by
    have hz : quantize 64 0 = 0 := by norm_num [quantize,trunc,decode]
    simp [LDL.times,LDL.roundC,hz]
  rw [h];exact round_tight _ _

/-- Absolute error in the Euclidean norm across all outputs of one row, in ulps. -/
def amp : ℕ → ℝ
  | 0 => 1.415
  | d+1 => (2*1.001*amp d) + 2.83*1.415^(d+1)

theorem amp_pos : 0 < amp d := by
  induction d with
  | zero => norm_num [amp]
  | succ d ih => rw [amp];positivity

theorem rms_round (h : Accurate w e d q) (hq : ‖q‖ = 1) (he : e ≤ 1/1000)
    {x X : RowData} (hx : ∀ i < 2^d, ‖x i-X i‖ ≤ 1.415*LDL.ulp 64) :
    ls d (radix w d x - linear w d X) ≤ (amp d)^2 * LDL.ulp 64 ^ 2 := by
  induction d generalizing q x X with
  | zero =>
    have hm := pow_le_pow_left₀ (norm_nonneg _) (hx 0 (by decide)) 2
    simpa [ls,radix,linear,path,amp,mul_pow] using hm
  | succ d ih =>
    have ht {i : ℕ} (hi : i < 2^d) := phase_norm h hq he hi
    rw [Accurate] at h
    let u := radix w d (fun i => x (2*i))
    let v := radix w d (fun i => x (2*i+1))
    let U := linear w d (fun i => X (2*i))
    let V := linear w d (fun i => X (2*i+1))
    let t : RowData := fun j => (v j - V j)*w d j
    let r : RowData := fun j => LDL.times 64 (v j) (w d j) - v j*w d j
    have hu : ls d (u-U) ≤ _ := ih h.2.2 (by simp [norm_pow,hq])
      (fun i hi => hx _ (by rw [pow_succ];omega))
    have hv : ls d (v-V) ≤ _ := ih h.2.2 (by simp [norm_pow,hq])
      (fun i hi => hx _ (by rw [pow_succ];omega))
    have hw : ls d t ≤ 1.001^2*ls d (v-V) := by
      apply ls_scaled
      intro i hi
      rw [Pi.sub_apply,show t i = (v i - V i)*w d i from rfl,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (ht hi) (norm_nonneg _)
    have hm : radix w (d+1) x - linear w (d+1) X =
        join d (u-U) t + join d 0 r := by
      funext j
      simp only [Pi.sub_apply,radix,linear_step,join,select,Pi.add_apply,Pi.zero_apply,
        t,r,u,U,v,V]
      split <;> ring
    rw [hm,amp]
    apply ls_plus (by have : 0 < amp d := amp_pos; positivity) (by positivity)
    · rw [ls_join]
      linarith only [hw,hu,hv,ls_zero (d := d) (u-U)]
    · have hr : ls d r ≤ 2^d * (2.83*LDL.ulp 64)^2 := ls_upper (fun i _ => times_tight _ _)
      rw [ls_join,show ls d 0 = 0 by simp [ls]]
      have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ 1.415^2 by norm_num) (d+1)
      rw [← pow_mul,Nat.mul_comm,pow_mul,pow_succ (2:ℝ)] at hc
      linarith only [hr,mul_le_mul_of_nonneg_right hc (sq_nonneg (2.83*LDL.ulp 64))]

theorem ls_fin (x : RowData) (hn : n = 2^d) :
    ls d x = energy (fun i : Fin n => x i) := by
  rw [ls,← hn, ← Fin.sum_univ_eq_sum_range (fun i => ‖x i‖^2)]
  rfl

theorem rms_embed (a : Plan p d e) (x : Vec p) :
    energy (embedding d x - ft (F p d) x) ≤ (amp (d+1))^2 * LDL.ulp 64 ^ 2 := by
  let r := roots p.n d
  let y : RowData := readRow (fun i => (x i : ℂ))
  have hy (i : ℕ) : (y i).im = 0 := by simp [y,readRow];split <;> simp
  have hr (i : ℕ) (_ : i < 2^(d+1)) : ‖twist r y i - y i*r i‖ ≤ 1.415*LDL.ulp 64 := by
    have hz : ((y i).re : ℂ) = y i := by apply Complex.ext <;> simp [hy]
    simpa only [twist,hz] using twist_tight (y i).re (r i)
  have h := rms_round (a.fit.full a.length) (by simp [norm_pow,a.fit.2.1]) a.tiny
    (x := twist r y) (X := fun i => y i*r i) hr
  rw [ls_fin _ a.length] at h
  refine le_trans (le_of_eq ?_) h
  congr 1; funext j
  simp only [Pi.sub_apply,embedding,forwardQ,run_eq,lin_sum _ _ _ a.length,ft,F,r,y,read_fin,
    mul_comm ((x _ : ℝ):ℂ),← mul_assoc]

theorem rms_init (a : Plan p d e) (hg : P.grid = 48) (hc : P.seedCut = radius)
    {W : ℝ} (hw : (amp (d+1))^2 * LDL.ulp 64 ^ 2 ≤ p.n * W^2)
    (z : Seed p → ℤ) (hz : z ∈ good (Seed p)) :
    es (initErr d P z) ≤ p.n*(p.mB*W^2) := by
  have hh (i : SpectralSampler.Row p) : energy (initErr d P z i) ≤ p.n*W^2 := by
    simp only [initErr,Pi.sub_apply,seedQ,decoded_input P hg hc hz]
    exact (rms_embed a (fun j => input z (index i j))).trans hw
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i).trans ?_
  simp [SpectralSampler.Row,Params.mB];ring_nf;exact le_rfl

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

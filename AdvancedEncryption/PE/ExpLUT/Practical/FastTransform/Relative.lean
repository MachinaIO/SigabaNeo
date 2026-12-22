import PE.ExpLUT.Practical.FastTransform.RMS

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {w W : Twiddle} {q : ℂ} {e : ℝ}

theorem split_real (f : ℕ → ℝ) (d : ℕ) : (∑ i ∈ Finset.range (2*d), f i) =
    (∑ i ∈ Finset.range d, f (2*i)) + (∑ i ∈ Finset.range d, f (2*i+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,ih,
      Finset.sum_range_succ,Finset.sum_range_succ]
    abel


def ev (x : RowData) (i : ℕ) := x (2*i)
def od (x : RowData) (i : ℕ) := x (2*i+1)

theorem ls_split (x : RowData) : ls (d+1) x = ls d (ev x) + ls d (od x) := by
  rw [ls,pow_succ',split_real]
  rfl

theorem decompose (w : Twiddle) (x : RowData) :
    linear w (d+1) x =
      join d (linear w d (ev x)) (fun i => linear w d (od x) i * w d i) := by
  funext j; exact linear_step w x j

theorem phase_gap (h : Accurate w e (d+1) q) {i : ℕ} (hi : i < 2^d) :
    ‖w d i - q^i‖ ≤ e := by
  rw [Accurate] at h
  simpa only [phase,ite_eq_left hi,Nat.mod_eq_of_lt hi] using h.1 i (by rw [pow_succ];omega)

theorem phase_pure (h : Accurate W 0 (d+1) q) {i : ℕ} (hi : i < 2^d) :
    W d i = q^i := sub_eq_zero.mp (norm_le_zero_iff.mp (phase_gap h hi))

theorem ls_exact (h : Accurate W 0 d q) (hq : ‖q‖ = 1) (x : RowData) :
    ls d (linear W d x) = 2^d * ls d x := by
  induction d generalizing q x with
  | zero => simp [ls,linear,path]
  | succ d ih =>
    rw [decompose,ls_join]
    have he : ls d (fun i => linear W d (od x) i * W d i) = ls d (linear W d (od x)) := by
      exact Finset.sum_congr rfl fun i hi => by
        simp only [phase_pure h (Finset.mem_range.mp hi),norm_mul,norm_pow,hq,one_pow,mul_one]
    rw [Accurate] at h
    rw [he,ih h.2.2 (by simp [norm_pow,hq]),ih h.2.2 (by simp [norm_pow,hq]),ls_split,pow_succ]
    ring

def dev (d : ℕ) (e : ℝ) := (1.02*d+1)*e

theorem ls_relative (h : Accurate w e d q) (hu : Accurate W 0 d q)
    (hq : ‖q‖ = 1) (he : 0 < e) (ht : e ≤ 1/1000) (hd : d ≤ 15)
    (x X : RowData) (hx : ∀ i < 2^d, ‖x i-X i‖ ≤ e*‖X i‖) :
    ls d (linear w d x - linear W d X) ≤ (dev d e)^2 * (2^d * ls d X) := by
  induction d generalizing q x X with
  | zero =>
    simpa [ls,linear,path,dev,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hx 0 (by decide)) 2
  | succ d ih =>
    have ht' {i : ℕ} (hi : i < 2^d) := phase_norm h hq ht hi
    have hg {i : ℕ} (hi : i < 2^d) : ‖w d i-W d i‖ ≤ e := by
      rw [phase_pure hu hi];exact phase_gap h hi
    rw [Accurate] at h hu
    let u := linear w d (ev x)
    let v := linear w d (od x)
    let U := linear W d (ev X)
    let V := linear W d (od X)
    let t : RowData := fun j => (v j - V j)*w d j
    let r : RowData := fun j => V j*(w d j-W d j)
    have hz : ‖q^2‖ = 1 := by simp [norm_pow,hq]
    have h₁ : ls d (u-U) ≤ _ := ih h.2.2 hu.2.2 hz (by omega) (ev x) (ev X)
      (fun i hi => hx _ (by rw [pow_succ];omega))
    have h₂ : ls d (v-V) ≤ _ := ih h.2.2 hu.2.2 hz (by omega) (od x) (od X)
      (fun i hi => hx _ (by rw [pow_succ];omega))
    have hw : ls d t ≤ 1.001^2*ls d (v-V) := by
      apply ls_scaled
      intro i hi
      unfold t;rw [Pi.sub_apply,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (ht' hi) (norm_nonneg _)
    have hr : ls d r ≤ e^2*ls d V := by
      apply ls_scaled
      intro i hi
      unfold r;rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hg hi) (norm_nonneg _)
    have hm : linear w (d+1) x - linear W (d+1) X =
        join d (u-U) t + join d 0 r := by
      funext j
      simp only [Pi.sub_apply,decompose,join,select,Pi.add_apply,Pi.zero_apply,
        t,r,u,U,v,V]
      split <;> ring
    have ha : 0 < 1.001*dev d e := by unfold dev;positivity
    have hb : 1.001*dev d e + e ≤ dev (d+1) e := by
      have hh : (d:ℝ) ≤ 14 := by exact_mod_cast (show d ≤ 14 by omega)
      unfold dev;push_cast;linarith [mul_le_mul_of_nonneg_right hh he.le]
    rw [hm,ls_split X]
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
      (mul_nonneg (by positivity) (add_nonneg (ls_zero _) (ls_zero _))))
    apply ls_plus ha he
    · rw [ls_join,pow_succ (2:ℝ) d]
      linarith only [hw,h₁,h₂,ls_zero (d := d) (u-U)]
    · rw [ls_join,show ls d 0 = 0 by simp [ls],pow_succ (2:ℝ) d]
      unfold V at hr
      rw [ls_exact hu.2.2 hz] at hr
      linarith only [hr,mul_nonneg (sq_nonneg e) (mul_nonneg (show 0 ≤ (2:ℝ)^d by positivity)
        (ls_zero (d := d) (ev X)))]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

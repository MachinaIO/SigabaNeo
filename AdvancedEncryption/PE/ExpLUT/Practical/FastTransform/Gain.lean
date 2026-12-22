import PE.ExpLUT.Practical.FastTransform.Frame

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
open Strict Finset
variable {f g : RowData} {a b : ℝ}

def wave (z : ℂ) : RowData := fun i => z^i

/-- Cost of applying a multiplier to any linear test bounded on the N tones. -/
def Gain (n : ℕ) (f : RowData) (a : ℝ) : Prop :=
  ∀ L : RowData →ₗ[ℂ] ℂ, ∀ R : ℝ, 0 ≤ R →
    (∀ z : ℂ, z^n = 1 → ‖L (wave z)‖ ≤ R) → ‖L f‖ ≤ a*R

theorem Gain.mono (h : Gain n f a) (hl : a ≤ b) : Gain n f b :=
  fun L R hR hv => (h L R hR hv).trans (mul_le_mul_of_nonneg_right hl hR)

theorem Gain.add (hf : Gain n f a) (hg : Gain n g b) : Gain n (f+g) (a+b) := by
  intro L R hR hv
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf L R hR hv) (hg L R hR hv))

def tested (L : RowData →ₗ[ℂ] ℂ) (g : RowData) : RowData →ₗ[ℂ] ℂ where
  toFun f := L (f*g)
  map_add' x y := by rw [add_mul,map_add]
  map_smul' z x := by rw [smul_mul_assoc,map_smul];rfl

theorem Gain.mul (hf : Gain n f a) (hg : Gain n g b) (hb : 0 ≤ b) :
    Gain n (f*g) (a*b) := by
  intro L R hR hv
  rw [mul_assoc]
  refine hf (tested L g) _ (mul_nonneg hb hR) fun z hz => ?_
  change ‖L (wave z * g)‖ ≤ _
  rw [mul_comm]
  refine hg (tested L (wave z)) R hR fun y hy => ?_
  change ‖L (wave y * wave z)‖ ≤ _
  rw [show wave y * wave z = wave (y*z) by funext i; simp [wave,mul_pow]]
  exact hv _ (by rw [mul_pow,hy,hz,mul_one])

theorem gain_const (z : ℂ) : Gain n (fun _ => z) ‖z‖ := by
  intro L R hR hv
  rw [show (fun _ : ℕ => z) = z • wave 1 by funext i; simp [wave],map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (hv 1 (one_pow n)) (norm_nonneg _)

theorem gain_zero : Gain n 0 0 := by
  have h := gain_const (n := n) 0
  rw [norm_zero] at h;exact h

theorem gain_series (hm : 0 < m) (hd : m ∣ n)
    (h : ∑ k ∈ range m, ‖coef m f k‖ ≤ m*a) :
    Gain n (fun i => f (i%m)) a := by
  intro L R hR hv
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (fun i => f (i%m)) = ∑ k ∈ range m, (coef m f k / m) • wave (tone m^k) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,wave,div_mul_eq_mul_div,← sum_div,
      invert hm,mul_div_cancel_left₀ _ hm']
  rw [he,map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hc : (∑ k ∈ range m, ‖coef m f k / (m:ℂ)‖) ≤ a := by
    simp only [norm_div,Complex.norm_natCast,← sum_div]
    rw [div_le_iff₀ (by positivity),mul_comm a]
    exact h
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hR)
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [map_smul,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply hv
  obtain ⟨l,rfl⟩ := hd
  rw [pow_mul,pow_right_comm _ k m,(tone_primitive hm).pow_eq_one,one_pow,one_pow]

def stepMask (b i : ℕ) := if i < 2^b then (0:ℂ) else 1

theorem mask_chord (hm : m = 2^(d+1)) (k : ℕ) :
    ‖1-conj (tone m^k)‖ * ‖coef m (stepMask d) k‖ ≤ 2 := by
  let z := conj (tone m^k)
  have hu : ‖z‖ = 1 := by simp [z,tone_unit,norm_pow]
  have hh : m = 2^d + 2^d := by rw [hm,pow_succ,mul_two]
  have hc : coef m (stepMask d) k = ∑ i ∈ range (2^d), z^(2^d+i) := by
    unfold coef
    conv_lhs => arg 1;rw [hh]
    rw [sum_range_add]
    have hz : (∑ i ∈ range (2^d), stepMask d i * (conj (tone m ^ k))^i) = 0 :=
      sum_eq_zero fun i hi => by simp [stepMask,mem_range.mp hi]
    rw [hz,zero_add]
    exact sum_congr rfl fun i _ => by simp [stepMask,z]
  have he : (1-z)*coef m (stepMask d) k = z^(2^d)-z^(2^d+2^d) := by
    rw [hc,mul_sum]
    have ht := sum_range_sub (fun i => -(z^(2^d+i))) (2^d)
    simp only [add_zero,neg_sub_neg] at ht
    refine Eq.trans (sum_congr rfl ?_) ht
    intro i _
    rw [← add_assoc,pow_succ];ring
  rw [← norm_mul,he]
  refine (norm_sub_le _ _).trans ?_
  norm_num [norm_pow,hu]

theorem mask_single (hm : m = 2^(d+1)) {k : ℕ} (h : 0 < k) (hk : k < m) :
    ‖coef m (stepMask d) k‖ ≤ ((m:ℝ)/2)*(1/(k:ℝ)+1/(m-k:ℝ)) := by
  let z := conj (tone m^k)
  have hl := mask_chord hm k
  have h₀ := chord hk
  rw [norm_sub_rev,show ‖(1:ℂ)-tone m^k‖ = ‖1-z‖ by
    rw [← Complex.norm_conj (1-tone m^k),map_sub,map_one]] at h₀
  have h₁ : _ ≤ (m:ℝ)*(2) := (mul_le_mul_of_nonneg_right h₀ (norm_nonneg (coef m (stepMask d) k))).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m))
  have hk' : 0 < (k:ℝ) := by exact_mod_cast h
  have hh : 0 < (m-k:ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  have hn : 0 ≤ (m:ℝ)/2 := by positivity
  rcases le_total (k:ℝ) (m-k) with hi|hi
  · rw [min_eq_left hi] at h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) hn)
    rw [← mul_div_assoc,mul_one,div_div,le_div_iff₀ (by positivity)]
    linarith
  · rw [min_eq_right hi] at h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) hn)
    rw [← mul_div_assoc,mul_one,div_div,le_div_iff₀ (by positivity)]
    linarith


theorem mask_gain (hd : 2^(d+1) ∣ n) :
    Gain n (fun i => stepMask d (i%2^(d+1))) (((d+1:ℕ):ℝ)+2) := by
  let m := 2^(d+1)
  have hm : m = 2^(d+1) := rfl
  have hp : 0 < m := by unfold m;positivity
  apply gain_series (f := stepMask d) hp hd
  have h₀ : ‖coef m (stepMask d) 0‖ ≤ (m:ℝ) := by
    simp only [coef,pow_zero,map_one,one_pow,mul_one]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans (by simp))
    unfold stepMask;split <;> simp
  have hh : harmonic (m-1) ≤ ((d+1:ℕ):ℝ)+1 := by
    refine le_trans (b := harmonic m) ?_ (hm.symm ▸ harmonic_two (d+1))
    unfold harmonic
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
  let F (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
  have hx (i : ℕ) (hi : i ∈ range (m-1)) :
      ‖coef m (stepMask d) (i+1)‖ ≤ ((m:ℝ)/2)*(F i+F (m-1-1-i)) := by
    rw [mem_range] at hi
    have he : ((m-1-1-i:ℕ):ℝ)+1 = m-((i+1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast; ring
    unfold F
    rw [he,← Nat.cast_add_one]
    exact mask_single hm (by omega) (by omega)
  have h₁ := sum_le_sum hx
  rw [← mul_sum,sum_add_distrib,sum_range_reflect] at h₁
  rw [← Nat.sub_add_cancel hp, sum_range_succ']
  simp only [Nat.sub_add_cancel hp]
  refine (add_le_add h₁ h₀).trans ?_
  change _ * (harmonic (m-1)+harmonic (m-1)) + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m)]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

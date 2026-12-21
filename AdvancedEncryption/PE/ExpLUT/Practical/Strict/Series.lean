import PE.ExpLUT.Practical.Strict.Tone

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

open Finset

variable {f : ℕ → ℂ} {w : ℂ} {a c : ℝ}

theorem coef_step (hm : 0 < m) (hz : f 0 = 0)
    (hb : ‖f m‖ ≤ m*a) (hs : ∀ i < m, ‖f (i+1) - f i - w‖ ≤ c)
    {k : ℕ} (h : 0 < k) (hk : k < m) :
    ‖coef m f k‖ ≤ ((m:ℝ)^2*(a+c)/4)*(1/(k:ℝ)+1/(m-k:ℝ)) := by
  let z := conj (tone m ^ k)
  have ht := tone_primitive hm
  have hu : ‖z‖ = 1 := by simp [z,tone_unit,norm_pow]
  have hp : z^m = 1 := by rw [show z = conj (tone m ^ k) from rfl,← map_pow,pow_right_comm,ht.pow_eq_one,one_pow,map_one]
  have hn : z ≠ 1 := by
    intro he
    have h₀ := congrArg (starRingEnd ℂ) he
    simp [z] at h₀
    exact h.ne' (ht.pow_inj hk hm (by simpa using h₀))
  have he : (1-z) * coef m f k + f m =
      ∑ i ∈ range m, (f (i+1)-f i-w)*z^(i+1) := by
    have ha := sum_range_sub (fun i => f i*z^i) m
    simp only [hz,zero_mul,sub_zero,hp,mul_one] at ha
    have hx (i : ℕ) : (f (i+1)-f i-w)*z^(i+1) =
        (f (i+1)*z^(i+1)-f i*z^i) + (1-z)*(f i*z^i) - w*z*z^i := by
      rw [pow_succ];ring
    simp_rw [hx]
    rw [sum_sub_distrib,sum_add_distrib,ha,← mul_sum,← mul_sum,cancel_geom hp hn,mul_zero,sub_zero,add_comm]
    rfl
  have hl : ‖1-z‖ * ‖coef m f k‖ ≤ (m:ℝ)*(a+c) := by
    rw [← norm_mul,← add_sub_cancel_right ((1-z) * _) (f m),he]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
      (sum_le_sum (g := fun _ => c) fun i hi => ?_)) hb).trans ?_)
    · rw [norm_mul,norm_pow,hu,one_pow,mul_one];exact hs i (mem_range.mp hi)
    · rw [sum_const,card_range,nsmul_eq_mul]; exact le_of_eq (by ring)
  have h₀ := chord hk
  rw [norm_sub_rev,show ‖(1:ℂ)-tone m^k‖ = ‖1-z‖ by
    rw [← Complex.norm_conj (1-tone m^k),map_sub,map_one]] at h₀
  have h₁ : _ ≤ (m:ℝ)*(m*(a+c)) := (mul_le_mul_of_nonneg_right h₀ (norm_nonneg (coef m f k))).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m))
  have hk' : 0 < (k:ℝ) := by exact_mod_cast h
  have hh : 0 < (m-k:ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  have h₂ := le_trans (mul_nonneg (mul_nonneg (by norm_num) (le_min hk'.le hh.le))
    (norm_nonneg _)) h₁
  rw [← mul_assoc (m:ℝ) (m:ℝ),← sq] at h₂ h₁
  rcases le_total (k:ℝ) (m-k) with hi|hi
  · rw [min_eq_left hi] at h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (div_nonneg h₂ (by norm_num)))
    rw [← mul_div_assoc,mul_one,div_div,le_div_iff₀ (by positivity)]
    linarith
  · rw [min_eq_right hi] at h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (div_nonneg h₂ (by norm_num)))
    rw [← mul_div_assoc,mul_one,div_div,le_div_iff₀ (by positivity)]
    linarith

theorem series_bound (hm : m = 2^d) (hz : f 0 = 0)
    (hb : ∀ i ≤ m, ‖f i‖ ≤ i*a) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hs : ∀ i < m, ‖f (i+1) - f i - w‖ ≤ c) :
    (∑ k ∈ range m, ‖coef m f k‖) ≤
      m * (m*a + m*(a+c)/2*((d:ℝ)+1)) := by
  have hp : 0 < m := by rw [hm];positivity
  have h₀ : ‖coef m f 0‖ ≤ (m:ℝ)*(m*a) := by
    simp only [coef,pow_zero,map_one,one_pow,mul_one]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => m*a) fun i hi =>
      (hb i (mem_range.mp hi).le).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_range.mp hi).le) ha)).trans ?_)
    simp
  have hh : harmonic (m-1) ≤ (d:ℝ)+1 := by
    refine le_trans (b := harmonic m) ?_ (hm.symm ▸ harmonic_two d)
    unfold harmonic
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
  let F (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
  have hx (i : ℕ) (hi : i ∈ range (m-1)) :
      ‖coef m f (i+1)‖ ≤ ((m:ℝ)^2*(a+c)/4)*(F i+F (m-1-1-i)) := by
    rw [mem_range] at hi
    have he : ((m-1-1-i:ℕ):ℝ)+1 = m-((i+1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast; ring
    unfold F
    rw [he,← Nat.cast_add_one]
    exact coef_step hp hz (hb m le_rfl) hs (by omega) (by omega)
  have h₁ := sum_le_sum hx
  rw [← mul_sum,sum_add_distrib,sum_range_reflect] at h₁
  rw [← Nat.sub_add_cancel hp, sum_range_succ']
  simp only [Nat.sub_add_cancel hp]
  refine (add_le_add h₁ h₀).trans ?_
  change _ * (harmonic (m-1)+harmonic (m-1)) + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (m:ℝ)^2*(a+c) by positivity)]


def rel (d i : ℕ) := conj (exactRoot d ^ i) * (power i (primitive d) - exactRoot d ^ i)

theorem rel_calendar :
    ∑ k ∈ Finset.range (2^14), ‖coef (2^14) (rel 14) k‖ ≤ ((2^14:ℕ):ℝ)*(129/10^14) := by
  let a : ℝ := 896/10^20
  let c : ℝ := 22/10^20
  let x := exactRoot 14
  let y := primitive 14
  have hx (i : ℕ) : ‖x^i‖ = 1 := by simp only [x,norm_pow,unit_root,one_pow]
  have hh (i : ℕ) (hi : i ≤ 2^14) : ‖power i y - x^i‖ ≤ i*a := by
    refine power_bound sharper14 (by norm_num [a]) ?_ (by norm_num [a,LDL.ulp])
    have : (i:ℝ) ≤ 2^14 := by exact_mod_cast hi
    unfold a; linarith
  refine (series_bound (d := 14) (a := a) (c := c) (w := conj x * (y-x))
    rfl (by simp [rel,power]) ?_ (by norm_num [a]) (by norm_num [c]) ?_).trans
    (by norm_num [a,c])
  · intro i hi
    rw [rel,norm_mul,Complex.norm_conj,norm_pow,unit_root,one_pow,one_mul]
    exact hh i hi
  intro i hi
  let v := power i y
  have h₀ : rel 14 (i+1) - rel 14 i - conj x*(y-x) =
      conj (x^(i+1))*((LDL.times 64 v y - v*y) + (v-x^i)*(y-x)) := by
    change conj (x^(i+1)) * (LDL.times 64 v y - x^(i+1)) -
      conj (x^i) * (v-x^i) - conj x*(y-x) = _
    rw [pow_succ,map_mul]
    linear_combination ((v-x^i)*conj (x^i)) * unimodular x (unit_root 14) +
      (conj x*(y-x)) * unimodular (x^i) (hx i)
  rw [h₀,norm_mul,Complex.norm_conj,hx,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (times_err _ _ _) (mul_le_mul (hh i hi.le)
    sharper14 (norm_nonneg _) (by unfold a; positivity))).trans ?_
  have : (i:ℝ) ≤ 2^14 := by exact_mod_cast hi.le
  unfold a c LDL.ulp;linarith

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict

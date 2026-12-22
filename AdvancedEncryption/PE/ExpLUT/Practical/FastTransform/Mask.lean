import PE.ExpLUT.Practical.FastTransform.Gain

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
open Strict
variable {w : Twiddle} {e : ℝ} {q : ℂ}

def mask (k i : ℕ) := stepMask k (i%2^(k+1))

theorem mask_even (k i : ℕ) : mask k i = if (i/2^k)%2 = 0 then 0 else 1 := by
  rw [mask,stepMask,pow_succ,← Nat.mod_mul_right_div_self]
  simp only [Nat.div_eq_zero_iff_lt (show 0 < 2^k by positivity)]

def expense (k : ℕ) (e : ℝ) : ℕ → ℝ
  | 0 => 0
  | d+1 => expense (k+1) e d + e*(((k+1:ℕ):ℝ)+2) +
      expense (k+1) e d * (e*(((k+1:ℕ):ℝ)+2))

theorem gain_path (h : Accurate w e d q) (hq : ‖q‖ = 1) (he : 0 ≤ e)
    (hk : 2^(k+d) ∣ n) {j : ℕ} (hj : j < 2^d) :
    ∃ f, Gain n f (expense k e d) ∧ ∀ i,
      path w d j (i/2^k) = (1 + f i) * (q^j)^(i/2^k) := by
  induction d generalizing k q j with
  | zero =>
    have hj' : j = 0 := by simpa using hj
    exact ⟨0,gain_zero,fun i => by simp [path,hj']⟩
  | succ d ih =>
    rw [Accurate] at h
    obtain ⟨f,hf,ef⟩ := ih h.2.2 (by simp [norm_pow,hq]) (k := k+1)
      (by rw [show k+1+d=k+(d+1) by omega];exact hk) (Nat.mod_lt j (by positivity))
    let A := q^j
    have ht : ((q^2)^(j%2^d)) = A^2 := by
      rw [pow_right_comm q j, ← pow_eq_pow_mod j (show (q^2)^(2^d) = 1 from by
        rw [pow_right_comm,h.2.1];norm_num)]
    let z := conj A * (phase w d j - A)
    have hu : ‖A‖ = 1 := by simp [A,norm_pow,hq]
    have hz : ‖z‖ ≤ e := by unfold z;rw [norm_mul,Complex.norm_conj,hu,one_mul];exact h.1 j hj
    have hm : 2^(k+1) ∣ n := (pow_dvd_pow 2 (show k+1 ≤ k+(d+1) by omega)).trans hk
    let g : RowData := (fun _ => z) * mask k
    have hg : Gain n g (e*(((k+1:ℕ):ℝ)+2)) :=
      ((gain_const z).mono hz).mul (mask_gain hm) (by positivity)
    refine ⟨f+g+f*g,(hf.add hg).add (hf.mul hg (by positivity)),fun i => ?_⟩
    have hi : i/2^k/2 = i/2^(k+1) := by rw [Nat.div_div_eq_div_mul,pow_succ]
    have ha : (1 + z)*A = phase w d j := by
      unfold z
      linear_combination (phase w d j - A) * unimodular A hu
    rw [path,hi,ef,ht,← pow_mul]
    simp only [Pi.add_apply,Pi.mul_apply,g,mask_even]
    split
    next h₀ =>
      have h₁ := Nat.div_add_mod (i/2^k) 2
      rw [hi,h₀] at h₁
      rw [show 2*(i/2^(k+1))=i/2^k by omega]
      change _ = _ * A^_
      ring
    next h₀ =>
      have h₁ := Nat.div_add_mod (i/2^k) 2
      rw [hi] at h₁
      have h₂ : i/2^k = 2*(i/2^(k+1))+1 := by omega
      change _ = _ * A^(i/2^k)
      rw [h₂,pow_succ,← ha]
      ring

theorem twist_gain (a : Plan p 14 (147/10^15)) :
    ∃ f, Gain p.n f (129/10^14) ∧ ∀ i,
      roots p.n 14 i = (1+f i) * (exactRoot 14)^i := by
  have hm : 2^14 ∣ p.n := by rw [a.size];exact dvd_mul_left _ _
  refine ⟨_,gain_series (by positivity) hm rel_calendar,fun i => ?_⟩
  have hr : exactRoot 14 ^ (2^14) = Complex.I := by
    rw [root_exp,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,
      show ((2^14:ℕ):ℝ) * angle 14 = Real.pi/2 by rw [angle,inv_pow]; push_cast; ring]
    simp
  let x := exactRoot 14 ^ (i%2^14)
  let y := power (i%2^14) (primitive 14)
  let g := Complex.I^(i/2^14)
  rw [roots,show p.n/2=2^14 by rw [a.size];norm_num,
    show exactRoot 14 ^ i = g*x by
      unfold g x; rw [← hr,← pow_mul,← pow_add,Nat.div_add_mod]]
  change g*y=(1+conj x*(y-x))*(g*x)
  linear_combination -(g*(y-x)) * unimodular x (by simp [x,norm_pow,unit_root])

theorem calendar_gain (a : Plan p 14 (147/10^15)) (j : Fin p.n) :
    ∃ f, Gain p.n f (234/10^13) ∧ ∀ i : Fin p.n,
      F p 14 j i - idealRoots p 14 j i = f i * idealRoots p 14 j i := by
  obtain ⟨g,hg,eg⟩ := twist_gain a
  obtain ⟨f,hf,ef⟩ := gain_path (a.fit.full a.length) (by simp [norm_pow,unit_root])
    a.pos (n := p.n) (k := 0) (by rw [Nat.zero_add,← a.length]) (j := j.val)
    (by rw [← a.length];exact j.isLt)
  refine ⟨f+g+f*g, ((hf.add hg).add (hf.mul hg (by norm_num))).mono ?_, fun i => ?_⟩
  · norm_num [expense]
  · simp only [pow_zero,Nat.div_one] at ef
    simp only [F,ef,eg,ordinal a.size,freq,Pi.add_apply,Pi.mul_apply,mul_pow]
    ring

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

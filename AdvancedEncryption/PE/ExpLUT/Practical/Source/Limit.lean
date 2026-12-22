import PE.ExpLUT.Practical.Source.Sharp

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}

/-! A uniform linear-center comparison at the new midpoint coefficient
still cannot certify a 2^-48 marginal fee. The obstruction uses simultaneous
quarter-index inputs. It is not a lower bound on the actual marginal TV. -/
variable (i : Fin p.n)

def pulse (t : ℤ) (a : Seed p) : ℤ := if (finProdFinEquiv.symm a : Fin p.mB × Fin p.n).2 = i then t else 0

theorem pulse_good (t : ℤ) (ht : t.natAbs ≤ 2) : pulse i t ∈ good (Seed p) := by
  intro j; unfold pulse
  split <;> norm_num [radius]; omega

theorem pulse_same (k : Fin p.tau) (t : ℤ) (l : Fin p.n) :
    pulse (p := p) i t (index (.inr k) l) = spike k i t (index (.inr k) l) := by
  simp only [pulse,index,Equiv.symm_apply_apply,spike,Pi.single_apply,EmbeddingLike.apply_eq_iff_eq]
  by_cases e : l = i
  · simp [e]
  · rw [ite_eq_right e,ite_eq_right (fun he => e (congrArg Prod.snd he))]

theorem pulse_decode (I : Input p) (P : Profile p) (k : Fin p.tau)
    (hg : P.grid = 48) (hc : P.seedCut = radius) (hf : bits P = 64)
    (t : ℤ) (ht : t.natAbs ≤ 2) :
    decoded I P (pulse i t) (.inr k,i) = quantize 64 (average P i t) := by
  have hw (j : Fin p.n) : white P (residues P (pulse i t)) (.inr k) j =
      white P (residues P (spike k i t)) (.inr k) j := by
    simp only [white,SpectralSampler.embed,residues,pulse_same i k t]
  rw [← spike_decode I P k i hg hc hf t ht]
  change quantize (bits P) ((∑ j, LDL.times (bits P) (conj (P.roots j i))
    (transformed I P (residues P (pulse i t)) (.inr k) j)).re / p.n) =
    quantize (bits P) ((∑ j, LDL.times (bits P) (conj (P.roots j i))
    (transformed I P (residues P (spike k i t)) (.inr k) j)).re / p.n)
  simp only [transformed,hw]

theorem pulse_energy (v : Coordinate p → ℝ) :
    ∑ k : Fin p.tau, v (.inr k,i)^2 ≤ v ⬝ᵥ v := by
  rw [dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg
    fun _ _ => mul_self_nonneg _) (Finset.sum_le_sum fun k _ => ?_)
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v (.inr k,j)*v (.inr k,j))
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem pulse_limit (I : Input p) (P : Profile p) (C : Transform p) {u : Accuracy}
    (hu : 0.155*u.c ≤ ε) (htau : 21 ≤ p.tau)
    (hg : P.grid = 48) (hc : P.seedCut = radius) (hf : bits P = 64)
    (hr : 1000000 ≤ bottomRoot P)
    (hb : ∀ j, Band (P.roots j i).re ∧ Band (P.roots j i).im) :
    ¬ ErrorBound u I P C := by
  intro h
  have hn : 0 < (p.n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have ha : 900000 * LDL.ulp 64 ≤ average P i 2 - 2 * average P i 1 := by
    unfold average
    rw [← mul_div_assoc, ← sub_div, le_div_iff₀ hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have ht := Finset.sum_le_sum (s := Finset.univ)
      fun j _ => term_defect _ _ (hb j) hr
    simpa [mul_comm] using ht
  let y (t : ℤ) := C *ᵥ realVec (pulse i t)
  let v (t : ℤ) := decoded I P (pulse i t) - y t
  have hy : y 2 = (2:ℝ) • y 1 := by
    have eq : realVec (pulse i 2) = (2:ℝ) • realVec (pulse i 1) := by
      funext a; simp only [realVec,pulse,Pi.smul_apply,smul_eq_mul]; split <;> norm_num
    unfold y
    rw [eq,mulVec_smul]
  have h₀ (k : Fin p.tau) : 890000 * LDL.ulp 64 ≤ v 2 (.inr k,i) - 2*v 1 (.inr k,i) := by
    simp only [v,Pi.sub_apply,pulse_decode i I P k hg hc hf 2 (by decide),
      pulse_decode i I P k hg hc hf 1 (by decide),Int.cast_ofNat,Int.cast_one,hy,Pi.smul_apply,smul_eq_mul]
    have h₁ := abs_le.mp (quantize_error 64 (average P i 2))
    have h₂ := abs_le.mp (quantize_error 64 (average P i 1))
    unfold LDL.ulp at *
    linarith
  have hf' (k : Fin p.tau) : (890000 * LDL.ulp 64)^2 ≤
      3*(v 2 (.inr k,i))^2 + 6*(v 1 (.inr k,i))^2 := by
    refine (pow_le_pow_left₀ (by unfold LDL.ulp; positivity) (h₀ k) 2).trans ?_
    linarith [sq_nonneg (v 2 (.inr k,i)+v 1 (.inr k,i))]
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => hf' i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum] at hl
  have hx (t : ℤ) (ht : t.natAbs ≤ 2) : ∑ k : Fin p.tau, v t (.inr k,i)^2 ≤ 2*u.c^2 :=
    (pulse_energy i (v t)).trans (h _ (pulse_good i t ht))
  have hl' : 21*(890000*LDL.ulp 64)^2 ≤ 18*u.c^2 := by
    linarith only [mul_le_mul_of_nonneg_right (show 21 ≤ (p.tau:ℝ) by exact_mod_cast htau)
      (sq_nonneg (890000*LDL.ulp 64)),hl,hx 2 (by decide),hx 1 (by decide)]
  unfold LDL.ulp at hl'
  unfold ε at hu
  linarith only [hl',pow_le_pow_left₀ (show 0 ≤ 0.155*u.c from mul_nonneg
    (by norm_num) (positive u).le) hu 2]

theorem small_midpoint_limit (I : Input small) (C : Transform small) {u : Accuracy}
    (h : 0.155*u.c ≤ ε) : ¬ErrorBound u I smallProfile C := by
  apply pulse_limit ⟨4,by decide⟩ I smallProfile C h (by decide) rfl rfl rfl
  · apply bottom_large _ rfl
    · exact_mod_cast (show 1500000 ≤ small.sigma ∧ small.sigma ≤ 2^29 by decide +kernel)
    · exact_mod_cast (show |smallProfile.roundingStd| ≤ 5 by decide +kernel)
    · exact_mod_cast (show |smallProfile.gadgetStd| ≤ 20000 by decide +kernel)
  · intro j
    apply root_band _ 3 _ small_table
    have eq : ((2*j.val+1)*4) % 32 % 8 = 4 := by omega
    change (↑(((2*j.val+1)*4) % 32 % 8) : ℝ) * ConcreteSpectral.angle 3 = _
    rw [eq, ConcreteSpectral.angle]
    norm_num
    ring


theorem noisy_midpoint_limit (I : Input smallNoisy) (C : Transform smallNoisy) {u : Accuracy}
    (h : 0.155*u.c ≤ ε) : ¬ErrorBound u I noisyProfile C := by
  apply pulse_limit ⟨4,by decide⟩ I noisyProfile C h (by decide) rfl rfl rfl
  · apply bottom_large _ rfl
    · exact_mod_cast (show 1500000 ≤ smallNoisy.sigma ∧ smallNoisy.sigma ≤ 2^29 by decide +kernel)
    · exact_mod_cast (show |noisyProfile.roundingStd| ≤ 5 by decide +kernel)
    · exact_mod_cast (show |noisyProfile.gadgetStd| ≤ 20000 by decide +kernel)
  · intro j
    apply root_band _ 3 _ noisy_table
    have eq : ((2*j.val+1)*4) % 32 % 8 = 4 := by omega
    change (↑(((2*j.val+1)*4) % 32 % 8) : ℝ) * ConcreteSpectral.angle 3 = _
    rw [eq, ConcreteSpectral.angle]
    norm_num
    ring


theorem calendar_midpoint_limit (I : Input calendar) (C : Transform calendar) {u : Accuracy}
    (h : 0.155*u.c ≤ ε) : ¬ErrorBound u I calendarProfile C := by
  apply pulse_limit ⟨8192,by decide⟩ I calendarProfile C h (by decide) rfl rfl rfl
  · apply bottom_large _ rfl
    · exact_mod_cast (show 1500000 ≤ calendar.sigma ∧ calendar.sigma ≤ 2^29 by decide +kernel)
    · exact_mod_cast (show |calendarProfile.roundingStd| ≤ 5 by decide +kernel)
    · exact_mod_cast (show |calendarProfile.gadgetStd| ≤ 20000 by decide +kernel)
  · intro j
    apply root_band _ 14 _ calendar_table
    have eq : ((2*j.val+1)*8192) % 65536 % 16384 = 8192 := by omega
    change (↑(((2*j.val+1)*8192) % 65536 % 16384) : ℝ) * ConcreteSpectral.angle 14 = _
    rw [eq, ConcreteSpectral.angle]
    norm_num
    ring


end
end AdvancedEncryption.ExpLUT.Practical.Source

import PE.ExpLUT.Practical.AdmissionRisk.Probe

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

variable {m d L l : ℕ}

/-- The phases come from the verified negacyclic Fourier system. Only its
orthogonality in degrees through 2k matters for the averaging identity. -/
theorem phase_mean (hn : p.n = 2*2^d) (hk : 2*k < p.n) (z : ℂ) :
    (2:ℝ)^(2*k) * (∑ j : Fin p.n, (conj (freq d j.val) * z).re ^ (2*k)) =
      (p.n:ℝ) * ((2*k).choose k:ℝ) * (‖z‖^2)^k := by
  have er (x : ℂ) : (2:ℂ) * (x.re:ℂ) = x + conj x := by
    apply Complex.ext <;> simp; ring
  apply Complex.ofReal_injective
  push_cast
  rw [Finset.mul_sum]
  simp_rw [← mul_pow, er, add_pow]
  rw [Finset.sum_comm]
  have aux (i : ℕ) (hi : i ∈ Finset.range (2*k+1)) :
      (∑ j : Fin p.n, (conj (freq d j.val) * z)^i *
        (conj (conj (freq d j.val) * z))^(2*k-i) * ((2*k).choose i:ℂ)) =
      (if i = k then (p.n:ℂ) else 0) * (z^i * (conj z)^(2*k-i) * ((2*k).choose i:ℂ)) := by
    rw [Finset.mem_range] at hi
    have ho := orthogonal hn ⟨i,by omega⟩ ⟨2*k-i,by omega⟩
    simp only [ordinal hn,Fin.ext_iff,show (i = 2*k-i) ↔ i = k by omega] at ho
    rw [← ho,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul,starRingEnd_self_apply,map_pow,mul_pow]
    ring
  rw [Finset.sum_eq_single k]
  · rw [aux k (by rw [Finset.mem_range];omega),ite_eq_left rfl,show 2*k-k=k by omega,
      ← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    ring
  · intro i hi ne
    rw [aux i hi,ite_eq_right ne,zero_mul]
  · intro hn'
    rw [Finset.mem_range] at hn'
    omega

def bracket (x y : CV m) := ∑ i, conj (x i) * y i

theorem rotate_inner (w : ℂ) (x y : CV m) :
    inner (w • x) y = (conj w * bracket x y).re := by
  simp only [inner, bracket,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,Complex.re_sum,
    mul_assoc]

theorem phase_factor (k l : ℕ) :
    (2:ℝ)^(2*k)* (gauss k*(l:ℝ)^k) =
      ((2*k).choose k:ℝ) * ((k.factorial:ℝ) * (2*(l:ℝ))^k) := by
  rw [choose_fact (by omega),show 2*k-k=k by omega,gauss,mul_pow, mul_comm 2 k,pow_mul]
  rw [mul_comm k 2]
  field_simp

/-- Convert real projection lower bounds to the complex radial moment.
No random rotations are needed in the experiment. -/
theorem complex_lower (hn : p.n = 2*2^d) (hk : 2*k < p.n) (hl : l+k ≤ L) (x : CV m) :
    (k.factorial:ℝ) * (2*(l:ℝ))^k * energy x ^ k ≤
      avg (probes m L) (fun v => (‖bracket x (vec v)‖^2)^k) := by
  have hp (j : Fin p.n) := probe_lower hl (freq d j.val • x)
  have hu (j : ℕ) : ‖freq d j‖ = 1 := by simp [freq,norm_pow,unit_root]
  simp_rw [en_unit (hu _),rotate_inner] at hp
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hp j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← avg_sum] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^(2*k) by positivity)
  rw [← avg_smul] at h'
  simp_rw [phase_mean hn hk, avg_smul] at h'
  have hq : 0 < ((2*k).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hpn : 0 < p.n := by omega
  apply (mul_le_mul_iff_right₀ (show 0 < (p.n:ℝ)*((2*k).choose k:ℝ) by positivity)).mp
  refine le_trans (le_of_eq ?_) h'
  rw [mul_left_comm ((2:ℝ) ^ (2*k)), ← mul_assoc _ (gauss k * _),phase_factor]
  ring

theorem bracket_le (V : Block m n) (x : CV m) (y : CV n) :
    ‖bracket (act V x) y‖^2 ≤ energy (pullback V y) * energy x := by
  have e : bracket (act V x) y = bracket x (pullback V y) := by
    simp only [bracket,act,pullback,map_sum,map_mul,starRingEnd_self_apply,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [e,bracket,mul_comm]
  have h := sum_norm_sq (fun i => conj (x i)) (pullback V y)
  rw [en_conj] at h
  exact h

/-- A violating direction forces a large two-sided probe integral. The
auxiliary phase system may be larger than the trapdoor transform. -/
theorem integral_lower (hn : p.n = 2*2^d) (hk : 2*k < p.n) (hl : l+k ≤ L) {V : Block m n} {s : ℝ}
    (bad : ¬ LDL.SpectralBound V s) :
    (gauss k*(l:ℝ)^k) * ((k.factorial:ℝ)*(2*(l:ℝ))^k) * (s^2)^k ≤ integral k L V := by
  unfold LDL.SpectralBound at bad
  obtain ⟨x,hx⟩ := not_forall.mp bad
  have hp : s^2 * energy x < energy (act V x) := lt_of_not_ge hx
  have he : 0 < energy x := by
    by_contra! e
    rw [en_zero x e] at hp
    simp [act,energy] at hp
  let c := gauss k*(l:ℝ)^k
  have hc : 0 ≤ c := mul_nonneg (gauss_pos k).le (by positivity)
  have hv (v : Probe n L) : c * (‖bracket (act V x) (vec v)‖^2)^k ≤
      avg (probes m L) (fun u => test V (vec u) (vec v) ^ (2*k)) * energy x^k := by
    simp_rw [test_left]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
      (bracket_le _ _ _) k) hc).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (probe_lower hl _) (pow_nonneg he.le _)
  have h := avg_mono (probes n L) hv
  rw [avg_smul,avg_mul] at h
  apply (mul_le_mul_iff_left₀ (pow_pos he k)).mp
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (complex_lower hn hk hl (act V x)) hc).trans h)
  have hf : 0 ≤ (k.factorial:ℝ)*(2*(l:ℝ))^k := by positivity
  rw [mul_assoc _ ((s^2)^k), ← mul_pow (s^2) (energy x), ← mul_assoc c _ (energy (act V x)^k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) he.le)
    hp.le k) (mul_nonneg hc hf)

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

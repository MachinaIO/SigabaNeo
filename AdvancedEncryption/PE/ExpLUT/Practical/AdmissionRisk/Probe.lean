import PE.ExpLUT.Practical.AdmissionRisk.Radial

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

variable {L m : ℕ}

abbrev Probe (m L : ℕ) := Fin m × Bool → Sample L

def probes (m L : ℕ) : PMF (Probe m L) := iid (Fin m × Bool) (walk L)

def vec (u : Probe m L) : CV m := fun i => ⟨step L (u (i,true)),step L (u (i,false))⟩

def inner (x y : CV m) := ∑ i, (conj (x i) * y i).re

def flat (x : CV m) (i : Fin m × Bool) := if i.2 then (x i.1).re else (x i.1).im

theorem flat_sq (x : CV m) : ∑ i, flat x i^2 = energy x := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm]
  simp [flat,Complex.normSq_apply,sq]

theorem vec_sq (u : Probe m L) : energy (vec u) = radiusSq u := by
  rw [← flat_sq,radiusSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨i,_|_⟩ := i <;> rfl

theorem inner_swap (x y : CV m) : inner x y = inner y x := by
  unfold inner
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re,mul_comm]

theorem inner_le (x y : CV m) : inner x y ^ 2 ≤ energy x * energy y := by
  rw [inner,← Complex.re_sum,← sq_abs]
  have h := sum_norm_sq (fun i => conj (x i)) y
  rw [en_conj] at h
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans h

theorem inner_lin (x : CV m) (u : Probe m L) :
    inner x (vec u) = lin (flat x) (step L) Finset.univ u := by
  rw [inner,lin,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [vec,flat,Complex.mul_re,add_comm]

theorem probe_lower {l : ℕ} (hl : l+k ≤ L) (x : CV m) :
    gauss k*(l:ℝ)^k * (energy x)^k ≤ avg (probes m L) (fun u => inner x (vec u) ^ (2*k)) := by
  simp_rw [inner_lin]
  have h := (linear_moments (walk_moments hl) (flat x) Finset.univ le_rfl).1
  rw [flat_sq,mul_pow,← mul_assoc] at h
  exact h

theorem probe_upper (m L k : ℕ) :
    avg (probes m L) (fun u => (energy (vec u))^k) ≤
      (2*(L:ℝ))^k * m.ascFactorial k := by
  simp_rw [vec_sq]
  exact radial _ (by simp [mul_comm]) _ _

abbrev Block (m n : ℕ) := Fin n → CV m

def act (V : Block m n) (x : CV m) : CV n := fun j => ∑ i, conj (V j i) * x i

def pullback (V : Block m n) (y : CV n) : CV m := fun i => ∑ j, V j i * y j

def test (V : Block m n) (x : CV m) (y : CV n) := inner y (act V x)

theorem test_left (V : Block m n) (x : CV m) (y : CV n) :
    test V x y = inner (pullback V y) x := by
  simp only [test,act,inner,pullback,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1; ring

def integral (k L : ℕ) (V : Block m n) :=
  avg (probes n L) (fun v => avg (probes m L) (fun u => test V (vec u) (vec v) ^ (2*k)))

theorem integral_pos (k L : ℕ) (V : Block m n) : 0 ≤ integral k L V := by
  exact avg_nonneg _ fun _ => avg_nonneg _ fun _ => by rw [pow_mul];positivity

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

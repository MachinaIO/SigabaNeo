import PE.ExpLUT.Practical.AdmissionRisk.Probe
import PE.ExpLUT.Practical.AdmissionRisk.Embedding

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

variable {d : ℕ}

theorem rev_ne (hn : p.n = 2*2^d) (j : Fin p.n) : j.rev ≠ j := by
  intro h
  have hl := congrArg Fin.val h
  rw [Fin.val_rev] at hl
  have := j.isLt
  omega

theorem real_energy (hn : p.n = 2*2^d) (j : Fin p.n) (z : ℂ) :
    ∑ i, (z * conj (idealRoots p d j i)).re^2 = (p.n:ℝ)/2 * ‖z‖^2 := by
  have he := rev_ne hn j
  have h₀ : ∑ i, (z * conj (idealRoots p d j i))^2 = 0 := by
    simp_rw [mul_pow,← Finset.mul_sum,sq (conj _)]
    have hh := row_ortho hn j.rev j
    rw [ite_eq_right he] at hh
    simp only [reverse_root hn] at hh
    rw [hh,mul_zero]
  have hu (i) : ‖conj (idealRoots p d j i)‖ = 1 := by
    simp [idealRoots,norm_pow,unit_root]
  have eq (x : ℂ) : x.re^2 = (‖x‖^2+(x^2).re)/2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq x,Complex.mul_re]
    ring
  simp_rw [eq,norm_mul,hu,mul_one]
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Complex.re_sum,h₀,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [Complex.zero_re]
  ring

def row (p : Params) (d : ℕ) (j : Fin p.n) (x : CV p.mBar) (y : CV p.tau)
    (i : Index p) := (conj (y i.2.1) * x i.1 * conj (idealRoots p d j i.2.2)).re

theorem row_energy (hn : p.n = 2*2^d) (j : Fin p.n) (x : CV p.mBar) (y : CV p.tau) :
    ∑ i, row p d j x y i ^ 2 = p.n/2 * energy x * energy y := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  unfold row
  simp_rw [real_energy hn,norm_mul,Complex.norm_conj,mul_pow]
  rw [energy,energy,Finset.mul_sum (a := (p.n:ℝ)/2),Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem test_expand (hq : 120 < p.q) (j : Fin p.n) (x : CV p.mBar) (y : CV p.tau)
    (z : Index p → Fin 121) :
    test (exactBlock (assemble p z) d j) x y = lin (row p d j x y) coeff Finset.univ z := by
  rw [lin,Fintype.sum_prod_type]
  simp only [test,inner,act,exactBlock,ft,assembled hq,map_sum,map_mul,Complex.conj_ofReal,
    Finset.sum_mul,Finset.mul_sum,Complex.re_sum,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => ?_
  unfold row
  dsimp only
  rw [← Complex.re_mul_ofReal]
  congr 1; ring

theorem test_upper (hn : p.n = 2*2^d) (hq : 120 < p.q) {μ : PMF (Fin 121)}
    (h : Marginal μ) (k : ℕ) (j : Fin p.n) (x : CV p.mBar) (y : CV p.tau) :
    avg (iid (Index p) μ) (fun z => test (exactBlock (assemble p z) d j) x y ^ (2*k)) ≤
      (gauss k * (4.58^2*(p.n:ℝ)/2)^k) * energy x^k * energy y^k := by
  simp_rw [test_expand hq]
  refine (linear_moments (scalar_moments h k) _ _ le_rfl).2.trans ?_
  rw [row_energy hn,show (4.58:ℝ)^2*(p.n/2 * energy x * energy y) =
    4.58^2*(p.n:ℝ)/2 * energy x * energy y by ring,mul_pow,mul_pow]
  exact le_of_eq (by ring)

def ceiling (p : Params) (k L : ℕ) :=
  (gauss k * (4.58^2*(p.n:ℝ)/2)^k) *
    ((2*(L:ℝ))^k * p.mBar.ascFactorial k) * ((2*(L:ℝ))^k * p.tau.ascFactorial k)

theorem integral_upper (hn : p.n = 2*2^d) (hq : 120 < p.q) {μ : PMF (Fin 121)}
    (h : Marginal μ) (k L : ℕ) (j : Fin p.n) :
    avg (iid (Index p) μ) (fun z => integral k L (exactBlock (assemble p z) d j)) ≤
      ceiling p k L := by
  let A := gauss k * (4.58^2*(p.n:ℝ)/2)^k
  have ha : 0 ≤ A := mul_nonneg (gauss_pos _).le (by positivity)
  have hv (v : Probe p.tau L) :
      avg (iid (Index p) μ) (fun z => avg (probes p.mBar L) (fun u =>
        test (exactBlock (assemble p z) d j) (vec u) (vec v) ^ (2*k))) ≤
      A*((2*(L:ℝ))^k * p.mBar.ascFactorial k)*energy (vec v)^k := by
    rw [avg_comm]
    refine (avg_mono _ (fun u => test_upper hn hq h k j (vec u) (vec v))).trans ?_
    rw [avg_mul,avg_smul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (probe_upper _ _ _) ha)
      (pow_nonneg (en_pos _) _)
  unfold integral
  rw [avg_comm]
  refine (avg_mono _ hv).trans ?_
  rw [avg_smul]
  exact mul_le_mul_of_nonneg_left (probe_upper _ _ _) (mul_nonneg ha (by positivity))

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

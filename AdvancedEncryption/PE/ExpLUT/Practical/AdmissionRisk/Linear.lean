import PE.ExpLUT.Practical.AdmissionRisk.Moments

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

variable [DecidableEq ι] {μ : PMF α} {f : α → ℝ} {l u : ℝ}

theorem keep_even (F : ℕ → ℝ) (h : ∀ j, F (2*j+1) = 0) (k : ℕ) :
    ∑ i ∈ Finset.range (2*k+1), F i = ∑ i ∈ Finset.range (k+1), F (2*i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,h,add_zero,Finset.sum_range_succ _ (k+1)]
    rw [show 2*k+1+1 = 2*(k+1) by omega]

def lin (a : ι → ℝ) (f : α → ℝ) (s : Finset ι) (x : ι → α) :=
  ∑ i ∈ s, a i*f (x i)

theorem lin_expand (a : ι → ℝ) (hf : Sym μ f)
    {i : ι} {s : Finset ι} (hi : i ∉ s) (n : ℕ) :
    avg (iid ι μ) (fun x => lin a f (insert i s) x ^ (2*n)) =
      ∑ j ∈ Finset.range (n+1), ((2*n).choose (2*j):ℝ) * (a i)^(2*j) *
        (avg μ (fun y => f y^(2*j)) * avg (iid ι μ) (fun x => lin a f s x^(2*(n-j)))) := by
  have hs (x) : lin a f (insert i s) x = a i*f (x i) + lin a f s x := Finset.sum_insert hi
  simp_rw [hs,add_pow]
  rw [avg_sum]
  have he (j : ℕ) :
      avg (iid ι μ) (fun x => (a i*f (x i))^j * (lin a f s x)^(2*n-j) * (2*n).choose j) =
      ((2*n).choose j:ℝ)* (a i)^j *
        (avg μ (fun y => f y^j) * avg (iid ι μ) (fun x => lin a f s x^(2*n-j))) := by
    have hx := independent μ i (fun y => f y^j) (fun x => lin a f s x^(2*n-j)) (by
      intro x y
      rw [lin,lin,unaffected hi (fun k t => a k*f t)])
    rw [avg_mul]
    simp only [mul_pow,mul_assoc,avg_smul]
    rw [hx]
    ring
  simp_rw [he]
  rw [keep_even _ (by intro j; rw [hf j,zero_mul,mul_zero])]
  simp only [Nat.mul_sub]

theorem gaussian_expand (a b w : ℝ) (n : ℕ) :
    gauss n*(w*(a^2+b))^n = ∑ j ∈ Finset.range (n+1),
      ((2*n).choose (2*j):ℝ)*a^(2*j) *
      (gauss j*w^j*(gauss (n-j)*(w*b)^(n-j))) := by
  rw [mul_add,add_pow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_pow w (a^2),pow_mul a]
  have hx := congrArg (fun z : ℝ => z*(a^2)^i*w^i*(w*b)^(n-i)) (gauss_split h)
  linarith only [hx]

theorem linear_moments (r : Moments μ f k l u) (a : ι → ℝ)
    (s : Finset ι) {n : ℕ} (hn : n ≤ k) :
    gauss n*(l*∑ i ∈ s, (a i)^2)^n ≤ avg (iid ι μ) (fun x => lin a f s x^(2*n)) ∧
    avg (iid ι μ) (fun x => lin a f s x^(2*n)) ≤ gauss n*(u*∑ i ∈ s,(a i)^2)^n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    cases n <;> simp [lin,gauss_zero,avg_const,Nat.mul_succ]
  | @insert i s hi ih =>
    have hl := r.lo
    have hu := r.hi
    rw [lin_expand a r.sym hi,Finset.sum_insert hi,gaussian_expand,gaussian_expand]
    constructor
    · refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn
      have h := ih ((Nat.sub_le n j).trans hn)
      have := gauss_pos (n-j)
      refine mul_le_mul_of_nonneg_left (mul_le_mul (r.bounds j hj').1 h.1
        (by positivity) (avg_nonneg μ fun _ => by rw [pow_mul];positivity)) ?_
      rw [pow_mul]; positivity
    · refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn
      have h := ih ((Nat.sub_le n j).trans hn)
      have := gauss_pos j
      refine mul_le_mul_of_nonneg_left (mul_le_mul (r.bounds j hj').2 h.2
        (avg_nonneg _ fun _ => by rw [pow_mul];positivity) (by positivity)) ?_
      rw [pow_mul]; positivity

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

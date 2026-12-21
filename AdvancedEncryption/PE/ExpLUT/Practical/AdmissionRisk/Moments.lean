import PE.ExpLUT.Practical.AdmissionRisk.Expectation

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

def gauss (k : ℕ) := ((2*k).factorial : ℝ)/(2^k * (k.factorial:ℝ))

theorem gauss_pos (k : ℕ) : 0 < gauss k := by unfold gauss; positivity

theorem gauss_zero : gauss 0 = 1 := by norm_num [gauss]

theorem gauss_succ (k : ℕ) : gauss (k+1) = (2*k+1:ℝ)*gauss k := by
  unfold gauss
  rw [show 2*(k+1) = 2*k+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ (2*k),
    Nat.factorial_succ k]
  push_cast
  have h : 0 < (k.factorial:ℝ) := by positivity
  rw [pow_succ]
  field_simp
  ring

theorem choose_fact {i : ℕ} (hi : i ≤ k) :
    (k.choose i:ℝ) = (k.factorial:ℝ)/(i.factorial*(k-i).factorial : ℝ) := by
  rw [eq_div_iff (by positivity)]
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi

theorem gauss_split {i : ℕ} (hi : i ≤ k) :
    ((2*k).choose (2*i) : ℝ)*gauss i*gauss (k-i) = (k.choose i:ℝ)*gauss k := by
  rw [choose_fact (show 2*i ≤ 2*k by omega),choose_fact hi,← Nat.mul_sub]
  unfold gauss
  have h : (2:ℝ)^k = 2^i * 2^(k-i) := by rw [← pow_add,Nat.add_sub_of_le hi]
  rw [h]
  have h₁ : 0 < (i.factorial:ℝ) := by positivity
  have h₂ : 0 < ((2*i).factorial:ℝ) := by positivity
  have h₃ : 0 < ((k-i).factorial:ℝ) := by positivity
  have h₄ : 0 < ((2*(k-i)).factorial:ℝ) := by positivity
  have h₅ : 0 < (k.factorial:ℝ) := by positivity
  field_simp

def Sym (μ : PMF α) (f : α → ℝ) :=
  ∀ i : ℕ, avg μ (fun z => f z^(2*i+1)) = 0

theorem sym_involution (μ : PMF α) (f : α → ℝ) (e : Equiv.Perm α)
    (hm : ∀ z, μ (e z) = μ z) (hf : ∀ z, f (e z) = -f z) : Sym μ f := by
  intro i
  have h := Equiv.sum_comp e (fun z => (μ z).toReal * f z^(2*i+1))
  have ho : Odd (2*i+1) := ⟨i,rfl⟩
  simp only [hm,hf,ho.neg_pow,mul_neg,Finset.sum_neg_distrib] at h
  unfold avg
  linarith

structure Moments (μ : PMF α) (f : α → ℝ) (k : ℕ) (l u : ℝ) : Prop where
  sym : Sym μ f
  lo : 0 ≤ l
  hi : 0 ≤ u
  bounds : ∀ i ≤ k, gauss i*l^i ≤ avg μ (fun z => f z^(2*i)) ∧
    avg μ (fun z => f z^(2*i)) ≤ gauss i*u^i

def coeff (i : Fin 121) := (i.val:ℝ)-60

theorem coeff_rev (i : Fin 121) : coeff i.rev = -coeff i := by
  have h : i.rev.val + i.val = 120 := by simp [Fin.rev]; omega
  have e : (i.rev.val:ℝ) + i.val = 120 := by exact_mod_cast h
  unfold coeff
  linarith

theorem coeff_range (i : Fin 121) : |coeff i| ≤ 60 := by
  have h : (i.val:ℝ) ≤ 120 := by exact_mod_cast (show i.val ≤ 120 by omega)
  unfold coeff
  rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem marginal_all {μ : PMF (Fin 121)} (h : Marginal μ) (k : ℕ) :
    avg μ (fun i => coeff i^(2*k)) ≤ gauss k*(4.58^2)^k := by
  induction k with
  | zero => simp [gauss_zero,avg_const]
  | succ k ih =>
    by_cases e : k+1 ≤ 200
    · rw [← pow_mul]; exact h.moment _ e
    have hk : (200:ℝ) ≤ k := by exact_mod_cast (show 200 ≤ k by omega)
    calc
      _ ≤ avg μ (fun i => (60:ℝ)^2 * coeff i^(2*k)) := by
        refine avg_mono μ fun i => ?_
        rw [show 2*(k+1) = 2+2*k by omega,pow_add]
        have hx := pow_le_pow_left₀ (abs_nonneg _) (coeff_range i) 2
        rw [sq_abs] at hx
        exact mul_le_mul_of_nonneg_right hx (by rw [pow_mul]; positivity)
      _ ≤ (2*k+1:ℝ)*4.58^2 * (gauss k*(4.58^2)^k) := by
        rw [avg_smul]
        have := gauss_pos k
        exact mul_le_mul (by linarith) ih
          (avg_nonneg μ fun _ => by rw [pow_mul];positivity) (by positivity)
      _ = _ := by rw [gauss_succ,pow_succ];ring

theorem scalar_moments {μ : PMF (Fin 121)} (h : Marginal μ) (k : ℕ) :
    Moments μ coeff k 0 (4.58^2) := by
  refine ⟨sym_involution μ coeff Fin.revPerm h.symm coeff_rev,le_rfl,by norm_num,
    fun i _ => ⟨?_,marginal_all h i⟩⟩
  cases i with
  | zero => simp [gauss_zero,avg_const]
  | succ i =>
    rw [zero_pow (by omega : i+1 ≠ 0),mul_zero]
    exact avg_nonneg μ fun _ => by rw [pow_mul];positivity

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

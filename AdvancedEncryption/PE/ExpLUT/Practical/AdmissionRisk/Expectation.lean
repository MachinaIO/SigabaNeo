import PE.ExpLUT.Practical.AdmissionRisk.Interface

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

def avg (μ : PMF α) (f : α → ℝ) := ∑ x, (μ x).toReal * f x

theorem avg_const (μ : PMF α) (c : ℝ) : avg μ (fun _ => c) = c := by
  rw [avg,← Finset.sum_mul,← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top μ x),
    show ∑ x, μ x = 1 by simpa only [tsum_fintype] using μ.tsum_coe, ENNReal.toReal_one,one_mul]

theorem avg_mono (μ : PMF α) {f g : α → ℝ} (h : ∀ z, f z ≤ g z) :
    avg μ f ≤ avg μ g :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) ENNReal.toReal_nonneg

theorem avg_nonneg (μ : PMF α) {f : α → ℝ} (h : ∀ z, 0 ≤ f z) : 0 ≤ avg μ f := by
  simpa only [avg_const] using avg_mono μ (f := fun _ => 0) h

theorem avg_congr (μ : PMF α) {f g : α → ℝ} (h : ∀ z, f z = g z) : avg μ f = avg μ g :=
  congrArg (avg μ) (funext h)

theorem avg_add (μ : PMF α) (f g : α → ℝ) :
    avg μ (fun x => f x + g x) = avg μ f + avg μ g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

theorem avg_smul (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    avg μ (fun x => c * f x) = c * avg μ f := by
  unfold avg; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_mul (μ : PMF α) (f : α → ℝ) (c : ℝ) :
    avg μ (fun x => f x * c) = avg μ f * c := by
  simp [avg,Finset.sum_mul,mul_assoc]

theorem avg_sum {γ : Type} (μ : PMF α) (s : Finset γ) (f : α → γ → ℝ) :
    avg μ (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg μ (fun x => f x i) := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_comm (μ : PMF α) (ν : PMF β) (f : α → β → ℝ) :
    avg μ (fun x => avg ν (f x)) = avg ν (fun y => avg μ (fun x => f x y)) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def iid (ι : Type) [Fintype ι] (μ : PMF α) := PMF.pi (fun _ : ι => μ)

variable [DecidableEq ι]

def exchange (i : ι) (w : (ι → α) × α) := (Function.update w.1 i w.2, w.1 i)

omit [Fintype ι] [Fintype α] in
theorem exchange_inv (i : ι) : Function.Involutive (exchange (α := α) i) := by
  rintro ⟨x,y⟩
  simp [exchange]

theorem resample (μ : PMF α) (i : ι) (f : (ι → α) → ℝ) :
    avg (iid ι μ) f = avg (iid ι μ) (fun x => avg μ (fun y => f (Function.update x i y))) := by
  let W := fun w : (ι → α) × α => (iid ι μ w.1).toReal * (μ w.2).toReal
  have hw (w : (ι → α) × α) : W (exchange i w) = W w := by
    simp only [W,exchange,iid,PMF.pi_apply, ENNReal.toReal_prod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    have e : (∏ a ∈ Finset.univ.erase i, (μ (Function.update w.1 i w.2 a)).toReal) =
        ∏ a ∈ Finset.univ.erase i, (μ (w.1 a)).toReal := by
      exact Finset.prod_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
    rw [e,← Finset.mul_prod_erase _ (fun a => (μ (w.1 a)).toReal) (Finset.mem_univ i)]
    ring
  let e := Equiv.ofBijective _ (exchange_inv (α := α) i).bijective
  have h : (∑ w : (ι → α) × α, W w*f (exchange i w).1) = ∑ w, W w*f w.1 := by
    refine Eq.trans ?_ (Equiv.sum_comp e (fun w => W w*f w.1))
    exact Finset.sum_congr rfl fun w _ => by change _ = W (exchange i w) * _; rw [hw]; rfl
  simp only [Fintype.sum_prod_type,W,exchange,mul_assoc,← Finset.mul_sum] at h
  have h₁ (x : ι → α) : ∑ y, (μ y).toReal*f x = f x := avg_const μ _
  simp_rw [h₁] at h
  exact h.symm

theorem independent (μ : PMF α) (i : ι) (f : α → ℝ) (g : (ι → α) → ℝ)
    (hg : ∀ x y, g (Function.update x i y) = g x) :
    avg (iid ι μ) (fun x => f (x i) * g x) = avg μ f * avg (iid ι μ) g := by
  rw [resample μ i]
  simp only [Function.update_self,hg,avg_mul,avg_smul]

omit [Fintype ι] [Fintype α] in
theorem unaffected {i : ι} {s : Finset ι} (hi : i ∉ s) (f : ι → α → ℝ) (x : ι → α) (y : α) :
    ∑ j ∈ s, f j (Function.update x i y j) = ∑ j ∈ s, f j (x j) := by
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

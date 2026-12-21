import PE.ExpLUT.Practical.AdmissionRisk.Moments

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

theorem sign_interval (k : ℕ) (x : ℝ) :
    (2*k+1:ℝ) * x^(2*k) ≤ ((1+x)^(2*k+1)-(-1+x)^(2*k+1))/2 ∧
    ((1+x)^(2*k+1)-(-1+x)^(2*k+1))/2 ≤
      (2*k+1:ℝ)*(((1+x)^(2*k)+(-1+x)^(2*k))/2) := by
  let a (i : ℕ) := (1+(-1:ℝ)^i)*x^(2*k-i)
  have h (i : ℕ) : 0 ≤ a i := by
    rcases Nat.even_or_odd i with e|e
    · obtain ⟨j,rfl⟩ := e
      unfold a
      rw [show j+j=2*j by omega]
      rw [← Nat.mul_sub,pow_mul,pow_mul,neg_sq]
      positivity
    · simp [a,e.neg_pow]
  have h₁ : (1+x)^(2*k+1)-(-1+x)^(2*k+1) =
      ∑ i ∈ Finset.range (2*k+1), a i * (2*k+1).choose (i+1) := by
    rw [add_pow,add_pow,← Finset.sum_sub_distrib,Finset.sum_range_succ']
    simp only [pow_zero,one_pow,one_mul,sub_self,add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold a
    rw [Nat.add_sub_add_right,pow_succ (-1:ℝ)]
    ring
  have h₂ : (1+x)^(2*k)+(-1+x)^(2*k) =
      ∑ i ∈ Finset.range (2*k+1), a i * (2*k).choose i := by
    rw [add_pow,add_pow,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold a; rw [one_pow]; ring
  rw [h₁,h₂]
  constructor
  · have hl := Finset.single_le_sum (f := fun i => a i * ((2*k+1).choose (i+1):ℝ))
      (fun i _ => mul_nonneg (h i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by omega : 0 < 2*k+1))
    rw [show a 0 = 2*x^(2*k) by norm_num [a],Nat.choose_one_right] at hl
    push_cast at hl
    linarith
  · rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by norm_num),Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (h i)
    have hk := Nat.add_one_mul_choose_eq (2*k) i
    exact_mod_cast (show (2*k+1).choose (i+1) ≤ (2*k+1)*(2*k).choose i by
      rw [hk]; exact Nat.le_mul_of_pos_right _ (by omega))

def coin : PMF Bool := PMF.uniformOfFintype Bool
def bit (x : Bool) : ℝ := if x then 1 else -1
def spin (s : Finset ι) (w : ι → Bool) := ∑ i ∈ s, bit (w i)

theorem coin_avg (f : Bool → ℝ) : avg coin f = (f true+f false)/2 := by
  simp [avg,coin,PMF.uniformOfFintype_apply,ENNReal.toReal_inv]
  ring

variable [DecidableEq ι]

theorem coin_interval (k : ℕ) (s : Finset ι) {i : ι} (hi : i ∈ s) :
    (2*k+1:ℝ) * avg (iid ι coin) (fun z => spin (s.erase i) z ^ (2*k)) ≤
      avg (iid ι coin) (fun z => bit (z i) * spin s z^(2*k+1)) ∧
    avg (iid ι coin) (fun z => bit (z i) * spin s z^(2*k+1)) ≤
      (2*k+1:ℝ) * avg (iid ι coin) (fun z => spin s z^(2*k)) := by
  have hx (z : ι → Bool) (y : Bool) :
      spin s (Function.update z i y) = bit y + spin (s.erase i) z := by
    rw [spin,← Finset.add_sum_erase _ _ hi,Function.update_self]
    exact congrArg (bit y + ·) (unaffected (Finset.notMem_erase i s) (fun _ => bit) z y)
  rw [resample coin i (fun z => bit (z i) * spin s z^(2*k+1)),
    resample coin i (fun z => spin s z^(2*k)),← avg_smul,← avg_smul]
  simp only [coin_avg,Function.update_self,hx,bit,ite_true,Bool.false_eq_true,ite_false,
    one_mul,neg_one_mul,← sub_eq_add_neg]
  exact ⟨avg_mono _ (fun z => (sign_interval k (spin (s.erase i) z)).1),
    avg_mono _ (fun z => (sign_interval k (spin (s.erase i) z)).2)⟩

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

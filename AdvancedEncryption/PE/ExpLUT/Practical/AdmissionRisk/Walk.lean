import PE.ExpLUT.Practical.AdmissionRisk.SignStep

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

variable [DecidableEq ι]

def spinMom (s : Finset ι) (k : ℕ) :=
  avg (iid ι coin) (fun z => spin s z^(2*k))

theorem spinMom_zero (s : Finset ι) : spinMom s 0 = 1 := by simp [spinMom,avg_const]

theorem spinMom_succ (s : Finset ι) (k : ℕ) : spinMom s (k+1) =
    ∑ i ∈ s, avg (iid ι coin) (fun z => bit (z i) * spin s z^(2*k+1)) := by
  rw [← avg_sum]
  refine avg_congr _ fun z => ?_
  rw [← Finset.sum_mul,show 2*(k+1) = 2*k+1+1 by omega,pow_succ']
  rfl

theorem spinMom_growth (s : Finset ι) (k : ℕ) :
    spinMom s (k+1) ≤ (s.card:ℝ)*(2*k+1)*spinMom s k := by
  rw [spinMom_succ]
  refine (Finset.sum_le_sum fun i hi => (coin_interval k s hi).2).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact le_rfl

theorem spinMom_upper (s : Finset ι) (k : ℕ) :
    spinMom s k ≤ gauss k*(s.card:ℝ)^k := by
  induction k with
  | zero => simp [spinMom_zero,gauss_zero]
  | succ k ih =>
    refine (spinMom_growth s k).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
    rw [gauss_succ,pow_succ]
    exact le_of_eq (by ring)

theorem spinMom_lower (k l : ℕ) (s : Finset ι) (hs : l+k ≤ s.card) :
    gauss k*(l:ℝ)^k ≤ spinMom s k := by
  induction k generalizing s with
  | zero => simp [spinMom_zero,gauss_zero]
  | succ k ih =>
    rw [spinMom_succ]
    have hl : (l:ℝ) ≤ s.card := by exact_mod_cast (show l ≤ s.card by omega)
    have hg := gauss_pos k
    calc
      _ = (l:ℝ)*((2*k+1:ℝ)*(gauss k*(l:ℝ)^k)) := by rw [gauss_succ,pow_succ];ring
      _ ≤ ∑ _i ∈ s, (2*k+1:ℝ)*(gauss k*(l:ℝ)^k) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hl (by positivity)
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hx := ih (s.erase i) (by rw [Finset.card_erase_of_mem hi];omega)
        exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (coin_interval k s hi).1

theorem spin_sym (s : Finset ι) : Sym (iid ι coin) (spin s) := by
  let f (z : ι → Bool) := fun i => !(z i)
  have h : Function.Involutive f := by intro z;funext i;simp [f]
  refine sym_involution _ _ (Equiv.ofBijective _ h.bijective) ?_ ?_
  · intro z
    simp [iid,coin,PMF.uniformOfFintype_apply]
  · intro z
    change spin s (f z) = _
    rw [spin,spin,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases hx : z i <;> simp [f,bit,hx]

abbrev Sample (L : ℕ) := Fin L → Bool
def walk (L : ℕ) : PMF (Sample L) := iid (Fin L) coin
def step (L : ℕ) (z : Sample L) := spin Finset.univ z

theorem walk_moments {L l : ℕ} (h : l+k ≤ L) :
    Moments (walk L) (step L) k l L := by
  refine ⟨spin_sym _, Nat.cast_nonneg _,Nat.cast_nonneg _, fun i hi => ⟨?_,?_⟩⟩
  · exact spinMom_lower i l Finset.univ (by simp;omega)
  · simpa only [spinMom,step,walk,Finset.card_univ,Fintype.card_fin] using spinMom_upper (Finset.univ : Finset (Fin L)) i

theorem walk_growth (L i : ℕ) :
    avg (walk L) (fun y => step L y^(2*(i+1))) ≤
      L*(2*i+1:ℝ)*avg (walk L) (fun y => step L y^(2*i)) := by
  simpa only [spinMom,step,walk,Finset.card_univ,Fintype.card_fin] using spinMom_growth (Finset.univ : Finset (Fin L)) i

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

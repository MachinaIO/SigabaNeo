import PE.ExpLUT.Practical.AdmissionRisk.Walk
import PE.ExpLUT.Practical.AdmissionRisk.Linear

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

variable {L : ℕ}

theorem binomial_step (x r : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), (2*i+1:ℝ)*(x^i*r^(k-i)*k.choose i) =
      (x+r)^k + 2*k*x*(x+r)^(k-1) := by
  have hx : (∑ i ∈ Finset.range (k+1), (i:ℝ)*(x^i*r^(k-i)*k.choose i)) =
      k*x*(x+r)^(k-1) := by
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ', Nat.succ_sub_one,add_pow, Finset.mul_sum]
      simp only [Nat.cast_zero,zero_mul,add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have e : ((k+1:ℕ):ℝ)*k.choose i = ((k+1).choose (i+1):ℝ)*((i+1:ℕ):ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq k i
      rw [Nat.add_sub_add_right,pow_succ x]
      calc
        _ = x*x^i*r^(k-i)*(((k+1).choose (i+1):ℝ)*((i+1:ℕ):ℝ)) := by ring
        _ = _ := by rw [← e]; ring
  simp only [add_mul,one_mul,Finset.sum_add_distrib,mul_assoc (2:ℝ) _ (_*_)]
  rw [← Finset.mul_sum,hx,← add_pow]
  ring

theorem walk_radial (L k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    avg (walk L) (fun x => step L x^2*(step L x^2+r)^k) ≤
      L * avg (walk L) (fun x => (step L x^2+r)^k + 2*k*step L x^2*(step L x^2+r)^(k-1)) := by
  simp_rw [← binomial_step,add_pow _ r k, Finset.mul_sum]
  rw [avg_sum,avg_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he (x : Sample L) : step L x^2*((step L x^2)^i*r^(k-i)*↑(k.choose i)) =
      step L x^(2*(i+1))*(r^(k-i)*↑(k.choose i)) := by rw [pow_mul,pow_succ];ring
  have hf (x : Sample L) : (2*i+1:ℝ)*((step L x^2)^i*r^(k-i)*↑(k.choose i)) =
      (2*i+1:ℝ)*(step L x^(2*i)*(r^(k-i)*↑(k.choose i))) := by rw [pow_mul];ring
  simp_rw [he,hf]
  rw [avg_mul,avg_smul,avg_mul,← mul_assoc (L:ℝ),← mul_assoc ((L:ℝ)*_)]
  exact mul_le_mul_of_nonneg_right (walk_growth L i) (by positivity)

variable [DecidableEq ι]

def radiusSq (v : ι → Sample L) := ∑ i, step L (v i)^2

theorem radial_component (L k : ℕ) (i : ι) :
    avg (iid ι (walk L)) (fun v => step L (v i)^2 * radiusSq v ^ k) ≤
      L * avg (iid ι (walk L)) (fun v => radiusSq v ^ k +
        2*k * step L (v i)^2 * radiusSq v ^ (k-1)) := by
  rw [resample (walk L) i,resample (walk L) i (fun v => radiusSq v ^ k +
        2*k * step L (v i)^2 * radiusSq v ^ (k-1)),← avg_smul]
  refine avg_mono _ fun v => ?_
  let r := ∑ j ∈ Finset.univ.erase i, step L (v j)^2
  have e (x : Sample L) : radiusSq (Function.update v i x) = step L x^2+r := by
    rw [radiusSq,← Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self]
    exact congrArg (step L x^2+·)
      (unaffected (Finset.notMem_erase i _) (fun _ t => step L t^2) v x)
  simp only [e,Function.update_self]
  exact walk_radial L k r (by unfold r; positivity)

theorem radial_step (ι : Type) [Fintype ι] [DecidableEq ι] (L k : ℕ) :
    avg (iid ι (walk L)) (fun v => radiusSq v ^ (k+1)) ≤
      L * ((Fintype.card ι:ℝ)+2*k)*avg (iid ι (walk L)) (fun v => radiusSq v ^ k) := by
  have he (v : ι → Sample L) : radiusSq v^(k+1) =
      ∑ i, step L (v i)^2 * radiusSq v ^ k := by rw [← Finset.sum_mul,pow_succ'];rfl
  have hf (v : ι → Sample L) : (∑ i, (radiusSq v ^ k +
        2*k * step L (v i)^2 * radiusSq v ^ (k-1))) =
      ((Fintype.card ι:ℝ)+2*k) * radiusSq v ^ k := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.sum_mul,← Finset.mul_sum]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one,pow_succ (radiusSq v)]
      unfold radiusSq
      ring
  simp_rw [he]
  rw [avg_sum]
  refine (Finset.sum_le_sum fun i _ => radial_component L k i).trans ?_
  rw [← Finset.mul_sum,← avg_sum]
  simp_rw [hf]
  rw [avg_smul,mul_assoc]

theorem radial {m : ℕ} (ι : Type) [Fintype ι] [DecidableEq ι] (hi : Fintype.card ι = 2*m)
    (L k : ℕ) :
    avg (iid ι (walk L)) (fun v => radiusSq v ^ k) ≤
      (2*(L:ℝ))^k * m.ascFactorial k := by
  induction k with
  | zero => simp [avg_const]
  | succ k ih =>
    refine (radial_step ι L k).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
    rw [Nat.ascFactorial_succ,hi,pow_succ]
    push_cast
    exact le_of_eq (by ring)

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

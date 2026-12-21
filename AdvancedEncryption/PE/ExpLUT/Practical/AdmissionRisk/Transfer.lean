import PE.ExpLUT.Practical.AdmissionRisk.Projection
import PE.ExpLUT.Practical.AdmissionRisk.Phase

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

open Stability

def threshold (k l : ℕ) (s₀ : ℝ) := (gauss k*(l:ℝ)^k) * ((k.factorial:ℝ)*(2*(l:ℝ))^k) * (s₀^2)^k

theorem transfer {γ : Type} [Fintype γ] {δ : Type} (μ : PMF γ) (m : γ → δ) (E : Set δ)
    (F : γ → ℝ) {a b : ℝ} (ha : 0 < a) (hf : ∀ x, 0 ≤ F x)
    (hw : ∀ x, m x ∈ E → a ≤ F x) (h : avg μ F ≤ b*a) :
    (μ.map m).toOuterMeasure E ≤ ENNReal.ofReal b := by
  classical
  rw [PMF.toOuterMeasure_map_apply]
  let S := m ⁻¹' E
  refine le_trans (le_of_eq (ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top μ S)).symm)
    (ENNReal.ofReal_le_ofReal ?_)
  rw [PMF.toOuterMeasure_apply,tsum_fintype, ENNReal.toReal_sum (fun x _ => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hx]; simp)]
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) h
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_left (hw x hx) ENNReal.toReal_nonneg
  · rw [Set.indicator_of_notMem hx,ENNReal.toReal_zero,zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hf x)

variable {P : Profile p} {d L l : ℕ} {s s₀ t e b : ℝ}

/-- Conjugate frequencies fail the exact spectral test together, even
though the quantized roots need not form exact conjugate pairs. -/
theorem paired_failure (hn : p.n = 2*2^d) (T : Trap p) (j : Fin p.n)
    (bad : ¬ LDL.SpectralBound (exactBlock T d j) s) :
    ¬ LDL.SpectralBound (exactBlock T d j.rev) s := by
  intro good
  apply bad
  intro x
  have hh := good (bar x)
  rw [exact_pair hn] at hh
  simpa only [LDL.energy,bar,← map_mul,← map_sum,Complex.norm_conj] using hh

/-- Markov bound from a family of exact moment tests. No independence
between different frequencies is used. -/
theorem risk_bound (ht : Table P d e) (hq : 120 < p.q) (hs : p.n*e^2 ≤ t^2)
    (he : 1.01*(t^2*rawCap p) + p.tau*(p.mBar*(101*(whiteLoss P)^2)) ≤ (1/10000:ℝ)^2)
    (hm : 1.000001*s₀^2 + 1000001*(1/10000:ℝ)^2 ≤ s^2)
    (hk : 2*k < calendar.n) (hl : l+k ≤ L) (hp : 0 < l) (hp' : 0 < s₀)
    (hnum : p.n * ceiling p k L ≤ b * (threshold k l s₀ + threshold k l s₀))
    {μ : PMF (Fin 121)} (h : Marginal μ) : risk P μ s ≤ ENNReal.ofReal b := by
  let F (z : Index p → Fin 121) (j : Fin p.n) :=
    integral k L (exactBlock (assemble p z) d j)
  have hn (z j) : 0 ≤ F z j := integral_pos _ _ _
  have ha : 0 < threshold k l s₀ := by
    have := gauss_pos k
    unfold threshold; positivity
  unfold risk law
  refine transfer (iid (Index p) μ) (assemble p) _ (fun z => ∑ j, F z j) (add_pos ha ha)
    (fun z => Finset.sum_nonneg fun i _ => hn z i) ?_ ?_
  · intro z hz
    have h₀ := mt (admitted_of_exact ht hq hs he hm z) hz
    obtain ⟨j,hj⟩ := not_forall.mp h₀
    have hj' := paired_failure ht.size _ _ hj
    have hpair : threshold k l s₀ + threshold k l s₀ ≤ F z j.rev + F z j :=
      add_le_add (integral_lower (p := calendar) (d := 14) rfl hk hl hj')
        (integral_lower (p := calendar) (d := 14) rfl hk hl hj)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := F z)
      (Finset.subset_univ ({j.rev,j} : Finset (Fin p.n))) (fun i _ _ => hn z i)
    rw [Finset.sum_pair (rev_ne ht.size j)] at hsum
    exact hpair.trans hsum
  · rw [avg_sum]
    refine (Finset.sum_le_sum fun i _ => integral_upper ht.size hq h k L i).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hnum

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

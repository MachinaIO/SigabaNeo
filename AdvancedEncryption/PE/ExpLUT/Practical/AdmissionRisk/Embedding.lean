import PE.ExpLUT.Practical.AdmissionRisk.Moments

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

open Stability
variable {P : Profile p} {d : ℕ} {t e s s₀ : ℝ}

theorem assembled (hq : 120 < p.q) (z : Index p → Fin 121)
    (a : Fin p.mBar) (b : Fin p.tau) (i : Fin p.n) :
    trapRow (assemble p z) a b i = coeff (z (a,b,i)) := by
  let _ : NeZero p.q := ⟨by omega⟩
  have he : ((assemble p z) a b i).valMinAbs = ((z (a,b,i)).val:ℤ)-60 := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨rfl,?_⟩
    rw [Set.mem_Ioc]
    have := (z (a,b,i)).isLt
    constructor <;> omega
  rw [trapRow,he,coeff]
  push_cast
  rfl

def rawCap (p : Params) : ℝ := p.tau*(p.mBar*(p.n*60^2))

theorem raw_bound (hq : 120 < p.q) (z : Index p → Fin 121) :
    rawEnergy (assemble p z) ≤ rawCap p := by
  have ht (b a i) : trapRow (assemble p z) a b i*trapRow (assemble p z) a b i ≤ 60^2 := by
    rw [assembled hq,← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (coeff_range _) 2
  exact (Finset.sum_le_sum (s := Finset.univ) fun b _ =>
    Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      Finset.sum_le_sum (s := Finset.univ) fun i _ => ht b a i).trans (by simp [rawCap])

theorem raw_check (P : Profile p) (hq : 120 < p.q) (z : Index p → Fin 121) :
    ∃ B, Check P (assemble p z) B (Real.sqrt (rawCap p)) := by
  let F j := ∑ i, energy (viewed P (assemble p z) j i)
  have hp (j) : 0 ≤ F j := Finset.sum_nonneg fun _ _ => en_pos _
  refine ⟨Real.sqrt (∑ j, F j), ?_,?_⟩
  · rw [Real.sq_sqrt (by unfold rawCap; positivity)]
    exact raw_bound hq z
  intro j x
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => hp i)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := F) (fun i _ => hp i) (Finset.mem_univ j)) (en_pos x))
  unfold F
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := sum_norm_sq (fun a => conj (viewed P (assemble p z) j i a)) x
  rw [en_conj] at h
  exact h

/-- Conversion from exact frequencies with a small explicit reserve.
The crude bound B above is used solely to call the generic error theorem. -/
theorem admitted_of_exact (ht : Table P d e) (hq : 120 < p.q) (hs : p.n*e^2 ≤ t^2)
    (he : 1.01*(t^2*rawCap p) + p.tau*(p.mBar*(101*(whiteLoss P)^2)) ≤ (1/10000:ℝ)^2)
    (hm : 1.000001*s₀^2 + 1000001*(1/10000:ℝ)^2 ≤ s^2)
    (z : Index p → Fin 121)
    (ok : ∀ j, LDL.SpectralBound (exactBlock (assemble p z) d j) s₀) :
    Admitted P (assemble p z) s := by
  obtain ⟨B,r⟩ := raw_check P hq z
  have hx := embed_error (h := 1/10000) r ht hs (by
    rw [Real.sq_sqrt (by unfold rawCap; positivity)]; exact he)
  intro j x
  let y := resp (p := p) (viewed P (assemble p z) j) x
  let w := resp (p := p) (exactBlock (assemble p z) d j) x
  have hy : energy (y-w) ≤ (1/10000:ℝ)^2*energy x := hx j x
  have hw : energy w ≤ s₀^2*energy x := ok j x
  have h := en_split w (y-w) 0.000001 (by norm_num)
  rw [add_sub_cancel] at h
  norm_num at h
  change energy y ≤ s^2*energy x
  linarith only [h,hy,hw,mul_le_mul_of_nonneg_right hm (en_pos x)]

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk

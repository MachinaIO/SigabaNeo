import PE.ExpLUT.Practical.Source.Residual

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}

/-- The only input restriction in the general theorem, applied before LDL. -/
def Admitted (P : Profile p) (T : Trap p) (s : ℝ) :=
  ∀ j, LDL.SpectralBound (viewed P T j) s

theorem spectral_row {m n : ℕ} {V : Fin m → CV n} (r : LDL.SpectralBound V s)
    (k : Fin m) : energy (V k) ≤ s^2 := by
  have he : ∑ i, conj (V k i) * V k i = (energy (V k):ℂ) := by
    simp only [energy,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h := (en_component (fun a => ∑ i, conj (V a i) * V k i) k).trans (r (V k))
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  change energy (V k)^2 ≤ s^2*energy (V k) at h
  nlinarith [sq_nonneg s]

theorem raw_le {T : Trap p} (r : Admitted P T s) (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (j : Fin p.n) :
    (∑ k, energy (exactBlock T d j k)) ≤ 1.01*(p.tau*s^2) +
      101*(1.01*(t^2*rawEnergy T) + p.tau*(p.mBar*(101*(whiteLoss P)^2))) := by
  have hx (k : Fin p.tau) :
      energy (exactBlock T d j k) ≤ 1.01*s^2 +
        101*(1.01*(t^2*∑ a, trapRow T a k ⬝ᵥ trapRow T a k)+p.mBar*(101*(whiteLoss P)^2)) := by
    let u := viewed P T j k
    let v := exactBlock T d j k
    have hl : energy (v-u) ≤
        1.01*(t^2*∑ a, trapRow T a k ⬝ᵥ trapRow T a k)+p.mBar*(101*(whiteLoss P)^2) := by
      have h₁ := Finset.sum_le_sum (s := Finset.univ) fun a _ => trap_entry ht hs j (trapRow T a k)
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
      rw [show energy (v-u) = energy (u-v) by simp [energy,norm_sub_rev]]
      exact h₁
    have h := en_split u (v-u) 0.01 (by norm_num)
    rw [add_sub_cancel] at h
    norm_num at h
    have he : energy u ≤ s^2 := spectral_row (r j) k
    change energy v ≤ _
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) fun k _ => hx k
  rw [Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  unfold rawEnergy
  linarith

theorem raw_parseval {T : Trap p} (hn : p.n = 2*2^d) :
    ∑ j, ∑ k, energy (exactBlock T d j k) = p.n*rawEnergy T := by
  unfold rawEnergy energy exactBlock
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => plancherel_sq hn (trapRow T a k)

theorem to_check {T : Trap p} (r : Admitted P T s) (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (hu : 101*(1.01*t^2) < 1)
    (hb : 1.01*(p.tau*s^2) +
      101*(1.01*(t^2*U^2) + p.tau*(p.mBar*(101*(whiteLoss P)^2))) ≤ U^2) :
    Check P T s U := by
  refine ⟨?_,r⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => raw_le r ht hs j
  rw [raw_parseval ht.size,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have h₁ := le_of_mul_le_mul_left h (show 0 < (p.n:ℝ) by rw [ht.size]; positivity)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hu)).mp
  linarith

end
end AdvancedEncryption.ExpLUT.Practical.Source

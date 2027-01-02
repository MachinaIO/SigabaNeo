import SigabaNeoStd.Lattices.Trapdoor.MP12.Scalar

/-!
# Independent draws with countably many outcomes

The finite-index product in Cslib requires finite outcomes. Here each
coordinate may instead have infinite support and a different mean.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

variable {ℓ : ℕ}

variable {n k : ℕ} {α : Type}

private theorem vector_sum : ∀ {n} (p : Fin n → PMF α),
    (∑' z : Fin n → α, ∏ i, p i (z i)) = 1
  | 0, _ => by simp
  | n+1, p => by
    rw [← (Fin.consEquiv fun _ : Fin (n+1) ↦ α).tsum_eq, tsum_prod']
    refine Eq.trans (tsum_congr (g := fun a ↦ p 0 a) fun a ↦ ?_) (p 0).tsum_coe
    simp only [Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_mul_left, vector_sum (fun i : Fin n ↦ p i.succ), mul_one]

def vector (p : Fin n → PMF α) : PMF (Fin n → α) :=
  ⟨fun z ↦ ∏ i, p i (z i), by rw [← vector_sum p]; exact CompleteLattice.summable.hasSum⟩

theorem vector_apply (p : Fin n → PMF α) (z : Fin n → α) :
    vector p z = ∏ i, p i (z i) := rfl

theorem Balanced.vectorize {β : Type} [DecidableEq β] {law : β → PMF α}
    {synd : α → β} {weight : α → ℝ≥0∞} (h : Balanced ℓ k law synd weight) (n : ℕ) :
    Balanced ℓ (n*k) (fun v : Fin n → β ↦ vector fun i ↦ law (v i))
      (fun z i ↦ synd (z i)) (fun z ↦ ∏ i, weight (z i)) := by
  obtain ⟨d, hd, ht, hl⟩ := h
  refine ⟨d^n, ENNReal.pow_pos hd _, ENNReal.pow_lt_top ht, fun v z ↦ ?_⟩
  have hh := Band.prod Finset.univ fun i ↦ hl (v i) (z i)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const] at hh
  rw [vector_apply]
  split_ifs with he
  · have eq (i : Fin n) : synd (z i) = v i := congrFun he i
    simpa only [eq, ↓reduceIte] using hh
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have e : (∏ j, if synd (z j) = v j then weight (z j) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [e] at hh
    exact hh

theorem spherical_apply {s : ℝ} (hs : 7 ≤ s) (p : ZV n) :
    vector (fun _ ↦ scalar hs 0) p * scalarMass s 0 ^ n = rho (sq (realV p) / s^2) := by
  rw [vector_apply, sq, Finset.sum_div, rho_sum]
  have hp (i : Fin n) : rho (realV p i ^ 2 / s^2) =
      scalar hs 0 (p i) * scalarMass s 0 := by
    rw [scalar_weight, sub_zero]
    rfl
  simp only [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem spherical_law {s : ℝ} (hs : floorWidth ℓ ≤ s) (z : ZV n) :
    Band ℓ n (vector (fun _ ↦ scalar ((floorWidth_ge _).trans hs) 0) z * ENNReal.ofReal s ^ n)
      (rho (sq (realV z) / s^2)) := by
  have hl := Band.prod Finset.univ fun i ↦ scalar_law hs 0 (z i)
  simpa only [Finset.card_univ, Fintype.card_fin, mul_one, Finset.prod_mul_distrib,
    Finset.prod_const, vector_apply, sq, realV, Finset.sum_div, rho_sum, sub_zero] using hl


end
end SigabaNeo.Lattices.Trapdoor.MP12

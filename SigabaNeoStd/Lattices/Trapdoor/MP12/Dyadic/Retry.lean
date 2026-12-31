import SigabaNeoStd.Lattices.Trapdoor.MP12.Dyadic.Defs
import SigabaNeoStd.Lattices.Trapdoor.MP12.Retry

/-!
# Normalizers and bounded retries

Two laws with pointwise close unnormalized weights are close after
normalization. The first accepted proposal follows the conditional law of
one proposal, up to the probability that every proposal fails.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

open scoped ENNReal
open Cslib.Probability
noncomputable section

variable {α : Type} {p q : PMF α} {u v e : α → ℝ≥0∞} {M N : ℝ≥0∞}

private theorem weights_aux (hM0 : M ≠ 0) (hN0 : N ≠ 0) (hNt : N ≠ ⊤)
    (hp : ∀ x, p x * M = u x) (hq : ∀ x, q x * N = v x) (hvu : ∀ x, v x ≤ u x + e x)
    (hMN : M ≤ N) : CloseTo q p ((∑' x, e x) / N) := by
  apply closeTo_iff_tsum_tsub_le.2
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  simp only [← div_eq_mul_inv]
  refine tsum_le_tsum fun x ↦ tsub_le_iff_left.2 ?_
  have hMt : M ≠ ⊤ := (hMN.trans_lt (lt_top_iff_ne_top.2 hNt)).ne
  have hqx : q x = v x / N := by rw [ENNReal.eq_div_iff hN0 hNt, mul_comm, hq]
  have hpx : p x = u x / M := by rw [ENNReal.eq_div_iff hM0 hMt, mul_comm, hp]
  rw [hqx, hpx]
  calc v x / N ≤ (u x + e x) / N := ENNReal.div_le_div_right (hvu x) N
    _ = u x / N + e x / N := ENNReal.add_div
    _ ≤ u x / M + e x / N := add_le_add (ENNReal.div_le_div_left hMN _) le_rfl

/-- Unnormalized weights within `e` in both directions give laws within the
total of `e` relative to one of the two masses. -/
theorem closeTo_of_weights (hM0 : M ≠ 0) (hMt : M ≠ ⊤) (hN0 : N ≠ 0) (hNt : N ≠ ⊤)
    (hp : ∀ x, p x * M = u x) (hq : ∀ x, q x * N = v x)
    (huv : ∀ x, u x ≤ v x + e x) (hvu : ∀ x, v x ≤ u x + e x) :
    CloseTo p q ((∑' x, e x) / N) := by
  rcases le_total M N with h | h
  · exact (weights_aux hM0 hN0 hNt hp hq hvu h).symm
  · exact (weights_aux hN0 hM0 hMt hq hp huv h).mono (ENNReal.div_le_div_left h _)

variable (X : ℕ) (test : ℕ → PMF Bool)

/-- The probability that one proposal is accepted. -/
def accept : ℝ≥0∞ := ∑' z, attempt X test (some z)

theorem accept_add : accept X test + attempt X test none = 1 := by
  rw [accept, add_comm, ← Retry.tsum_option, PMF.tsum_coe]

theorem accept_ne_top : accept X test ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans (accept_add X test).le)

theorem draw_succ_apply (n : ℕ) (z : ℤ) : draw X test (n+1) z =
    attempt X test (some z) + attempt X test none * draw X test n z := by
  rw [draw, PMF.bind_apply, Retry.tsum_option, add_comm]
  congr 1
  simp only [PMF.pure_apply]
  rw [tsum_eq_single z (fun w hw ↦ by simp [hw.symm])]
  simp

/-- The law of an accepted proposal. -/
def accepted (h : accept X test ≠ 0) : PMF ℤ :=
  PMF.normalize (fun z ↦ attempt X test (some z)) h (accept_ne_top X test)

theorem accepted_weight (h : accept X test ≠ 0) (z : ℤ) :
    accepted X test h z * accept X test = attempt X test (some z) := by
  change attempt X test (some z) * (accept X test)⁻¹ * accept X test = _
  rw [mul_assoc, ENNReal.inv_mul_cancel h (accept_ne_top X test), mul_one]

theorem draw_le (h : accept X test ≠ 0) (n : ℕ) (z : ℤ) : draw X test n z ≤
    accepted X test h z + if z = 0 then attempt X test none ^ n else 0 := by
  induction n with
  | zero =>
    rw [draw, PMF.pure_apply, pow_zero]
    refine le_add_left (le_of_eq ?_)
    split_ifs <;> rfl
  | succ n ih =>
    rw [draw_succ_apply]
    calc _ ≤ attempt X test (some z) + attempt X test none *
          (accepted X test h z + if z = 0 then attempt X test none ^ n else 0) := by gcongr
      _ = accepted X test h z * (accept X test + attempt X test none) +
          if z = 0 then attempt X test none ^ (n+1) else 0 := by
        rw [mul_add (accepted X test h z), accepted_weight, pow_succ']
        split_ifs <;> ring
      _ = _ := by rw [accept_add, mul_one]

theorem draw_accepted (h : accept X test ≠ 0) (n : ℕ) :
    CloseTo (draw X test n) (accepted X test h) (attempt X test none ^ n) := by
  apply closeTo_iff_tsum_tsub_le.2
  calc _ ≤ ∑' z : ℤ, if z = 0 then attempt X test none ^ n else 0 :=
        tsum_le_tsum fun z ↦ tsub_le_iff_left.2 (draw_le X test h n z)
    _ = _ := tsum_ite_eq 0 _

/-- Accepted proposals are the only nonzero outputs. -/
theorem draw_eq_zero {z : ℤ} (hz : z ≠ 0) (h : attempt X test (some z) = 0) (n : ℕ) :
    draw X test n z = 0 := by
  induction n with
  | zero => simp [draw, PMF.pure_apply, hz]
  | succ n ih => rw [draw_succ_apply, h, ih, mul_zero, add_zero]

end
end SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

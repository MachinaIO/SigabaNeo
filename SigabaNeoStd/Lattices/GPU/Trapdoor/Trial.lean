import SigabaNeoStd.Lattices.Trapdoor.MP12.Stream
import SigabaNeoStd.Lattices.GPU.Trapdoor.Proposal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Cutoff
import SigabaNeoStd.Lattices.GPU.Trapdoor.Pi
import SigabaNeoStd.Lattices.GPU.Trapdoor.Mass

/-!
# One finite Gaussian trial

A fixed-point threshold and a uniform 192-bit integer implement the
conditional comparison. The distance estimate counts rejections too,
so it can be composed before running a bounded batch.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

namespace Geometric

variable {s c : ℝ} {h : ℕ} {z : ℤ}

/-- Q32.224 argument, with a harmless saturation at 64. -/
def threshold (s c : ℝ) (h : ℕ) (z : ℤ) : ℕ :=
  cutoff piUp ⌊2^224 * exponent s c z⌋₊ (offset ⌊c⌋ z / h)

theorem threshold_le (s c : ℝ) (h : ℕ) (z : ℤ) : threshold s c h z ≤ 2^192 := by
  unfold threshold cutoff
  split
  · exact Nat.zero_le _
  · exact (min_le_left _ _).trans (Nat.sub_le _ _)

def proposal (s c : ℝ) (h : ℕ) [NeZero h] : PMF (Option ℤ) :=
  trial ⌊c⌋ h (threshold s c h)

theorem offset_le (c : ℝ) (z : ℤ) : (offset ⌊c⌋ z : ℝ) ≤ |(z:ℝ)-c| := by
  unfold offset
  split
  · rename_i hz
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hz), Int.cast_sub]
    linarith [Int.floor_le c, neg_le_abs ((z:ℝ)-c)]
  · rename_i hz
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub, Int.cast_sub, Int.cast_one]
    linarith [Int.lt_floor_add_one c, le_abs_self ((z:ℝ)-c)]

theorem offset_lt (c : ℝ) (z : ℤ) : |(z:ℝ)-c| ≤ (offset ⌊c⌋ z : ℝ) + 1 := by
  unfold offset
  split
  · rename_i hz
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hz), Int.cast_sub]
    have hz' : (z:ℝ) ≤ (↑⌊c⌋:ℝ) := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith [Int.floor_le c])]
    linarith [Int.lt_floor_add_one c]
  · rename_i hz
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub, Int.cast_sub, Int.cast_one]
    have hz' : (↑⌊c⌋:ℝ) + 1 ≤ z := by exact_mod_cast (show ⌊c⌋+1 ≤ z by omega)
    rw [abs_of_nonneg (by linarith [Int.lt_floor_add_one c])]
    linarith [Int.floor_le c]

theorem in_window [NeZero h] : offset ⌊c⌋ z / h < 16 ↔ z ∈ window c h := by
  rw [Nat.div_lt_iff_lt_mul (NeZero.pos h), window, Finset.mem_Ioc, offset]
  split <;> omega

theorem proposal_support [NeZero h] (hz : some z ∈ (proposal s c h).support) :
    |(z:ℝ) - c| ≤ 16 * h := by
  have ht := (PMF.mem_support_iff _ _).mp hz
  rw [proposal, trial_some _ _ _ (threshold_le _ _ _)] at ht
  split at ht
  · rename_i ha
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos h)] at ha
    exact (offset_lt c z).trans (by exact_mod_cast (show offset ⌊c⌋ z + 1 ≤ 16*h from ha))
  · exact (ht rfl).elim

theorem point [NeZero h] (p : Scale s h) (c : ℝ) (z : ℤ) :
    proposal s c h (some z) ≤ ENNReal.ofReal (weight s c h z) ∧
    ENNReal.ofReal (weight s c h z) ≤ proposal s c h (some z) + error s c h z := by
  rw [proposal, trial_some _ _ _ (threshold_le _ _ _)]
  have hf := p.positive
  have hs : 0 < s := by linarith [p.width]
  split
  · rename_i hb
    let b := offset ⌊c⌋ z / h
    have hp : 0 ≤ 2^224 * exponent s c z := by unfold exponent; positivity
    have bound := cutoff_bound piUp_bounds hb ⟨Nat.floor_le hp, Nat.lt_floor_add_one _⟩
    have he := envelope (exponent_ge p (b := b) (z := z)
      ((show (b:ℝ)*h ≤ (offset ⌊c⌋ z : ℝ) by exact_mod_cast Nat.div_mul_le_self _ _).trans
        (offset_le c z)))
    rw [min_eq_right he] at bound
    let v := (threshold s c h z : ℝ) / 2^192 / (4*h*2^b)
    have h1 : v ≤ weight s c h z := by
      rw [weight]
      unfold v
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_right bound.1 (by positivity : 0 ≤ 4*(h:ℝ))).trans_eq
        (by ring)
    have h2 : weight s c h z ≤ v + 1/2^190/(4*h) := by
      have e : 1/2^190 ≤ (2:ℝ)^b * (1/2^190) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      rw [weight]
      unfold v
      rw [div_mul_eq_div_div_swap _ (4 * (h:ℝ)) (2^b), ← add_div, div_le_div_iff_of_pos_right (by positivity),
        ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      change (Real.exp _ - _) * 2^b ≤ (threshold s c h z : ℝ) / 2^192
      dsimp only [threshold, b] at e ⊢
      linarith [bound.2]
    refine ⟨ENNReal.ofReal_le_ofReal h1, (ENNReal.ofReal_le_ofReal h2).trans ?_⟩
    rw [error, ite_eq_left (in_window.mp hb),
      ENNReal.ofReal_add (by unfold v; positivity) (by positivity)]
    exact add_le_add le_rfl le_self_add
  · rename_i hb
    have hd : (16 : ℝ)*h ≤ |(z:ℝ)-c| := by
      refine le_trans ?_ (offset_le _ _)
      exact_mod_cast (Nat.le_of_not_lt ((Nat.div_lt_iff_lt_mul (NeZero.pos h)).not.mp hb))
    have he : 64 ≤ exponent s c z := by exact le_trans (by norm_num) (exponent_ge (b := 16) p hd)
    refine ⟨zero_le, ?_⟩
    rw [error, ite_eq_right (mt in_window.mpr hb), zero_add, zero_add, rho,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (tail he)

/-- Turning a pointwise deficit into a distance between trials, including rejection. -/
theorem trial_close {P Q : PMF (Option ℤ)} {e : ℤ → ℝ≥0∞}
    (h : ∀ z, P (some z) ≤ Q (some z) ∧ Q (some z) ≤ P (some z) + e z) :
    CloseTo P Q (∑' z, e z) := by
  have h1 := tsum_le_tsum (fun z ↦ (h z).1)
  have he : P none + ∑' z, P (some z) = 1 := by rw [← Retry.tsum_option, PMF.tsum_coe]
  have hf : Q none + ∑' z, Q (some z) = 1 := by rw [← Retry.tsum_option, PMF.tsum_coe]
  have hn : Q none ≤ P none := by
    apply ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_add_self.trans he.le))
    exact (add_le_add le_rfl h1).trans (hf.le.trans he.ge)
  apply CloseTo.symm
  rw [closeTo_iff_tsum_tsub_le, Retry.tsum_option, tsub_eq_zero_of_le hn, zero_add]
  exact tsum_le_tsum fun z ↦ tsub_le_iff_left.mpr (h z).2

open SigabaNeo.Lattices.Trapdoor.MP12.Stream

/-- The complete trial uses 16 bucket bits, the side, the offset and
the comparison integer. The estimate is uniform over every center. -/
theorem proposal_close [NeZero h] (p : Scale s h) (c : ℝ) :
    CloseTo (proposal s c h) (thin (rate s c h) (rate_le p c) (scalar p.width c)) (1/2^180) := by
  refine (trial_close (e := error s c h) ?_).mono (error_sum p c)
  intro z
  rw [thin_some, rate_weight p]
  exact point p c z

theorem proposal_step {α : Type} {k : ℕ} [NeZero h] {next : ℤ → Plan α k}
    {pmin : ℝ≥0∞} {f : ℤ → PMF α}
    (p : Scale s h) (ha : pmin ≤ rate s c h)
    (hnext : ∀ y, Models (1/2^180) pmin (next y) (f y)) :
    Models (1/2^180) pmin (.step (proposal s c h) next) ((scalar p.width c).bind f) :=
  .step (rate_le p c) ha (proposal_close p c) hnext

end Geometric

end
end SigabaNeo.Lattices.GPU.Trapdoor

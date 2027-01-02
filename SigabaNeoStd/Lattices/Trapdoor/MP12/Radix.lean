import SigabaNeoStd.Lattices.Trapdoor.MP12.Digits

/-!
# Lifting a modular target before decomposing it

The minimal prefix covers all residues. The Gaussian on the integer lift
uses the actual squared gadget length, including the top digit. Neither the
modulus nor the radix needs to be a power of two or a prime.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

variable {ℓ : ℕ}

open Digits

variable {q b n : ℕ} {g : ℝ}

/-- Public conditions for a prefix of n+1 digits. -/
structure Radix (q b n : ℕ) (g : ℝ) (ℓ : ℕ := 0) : Prop where
  base : 2 ≤ b
  minimal : b^n < q
  cover : q ≤ b^(n+1)
  width : 8*(min b q : ℕ)*amp ℓ ≤ g

namespace Radix

theorem modulus (h : Radix q b n g ℓ) : 2 ≤ q := by
  have := Nat.one_le_pow n b (by have := h.base; omega)
  have := h.minimal
  omega

theorem width_ge (h : Radix q b n g ℓ) : 16 * amp ℓ ≤ g := by
  have e : (2:ℝ) ≤ ↑(min b q) := by exact_mod_cast le_min h.base h.modulus
  linarith [h.width, mul_le_mul_of_nonneg_right e (amp_pos ℓ).le]

theorem g_pos (h : Radix q b n g ℓ) : 0 < g := by linarith [h.width_ge, amp_pos ℓ]

theorem digits (h : Radix q b n g ℓ) : wide ℓ b g n := by
  by_cases hn : n = 0
  · subst n
    exact fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)
  have hb : b ≤ q := le_trans (by simpa using
    (Nat.pow_le_pow_right (show 0 < b by have := h.base; omega) (show 1 ≤ n by omega)))
    h.minimal.le
  apply wide_of h.base
  simpa only [min_eq_left hb] using h.width

def liftWidth (q b n : ℕ) (g : ℝ) := g * Real.sqrt (norm b n) / (q:ℝ)

theorem lift_width (h : Radix q b n g ℓ) : floorWidth ℓ ≤ liftWidth q b n g := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by have := h.modulus; omega)
  have hn := norm_pos b n
  have hd : (b:ℝ)^n ≤ Real.sqrt (norm b n) := by
    nlinarith [Real.sq_sqrt hn.le, norm_ge b n, Real.sqrt_nonneg (norm b n)]
  have hm : (q:ℝ) ≤ ↑(min b q) * (b:ℝ)^n := by
    rcases le_total b q with hb | hq
    · rw [min_eq_left hb, ← pow_succ']
      exact_mod_cast h.cover
    · rw [min_eq_right hq]
      have hb' := Nat.one_le_pow n b (by have := h.base; omega)
      exact le_mul_of_one_le_right hp.le (by exact_mod_cast hb')
  rw [liftWidth, le_div_iff₀ hp]
  have he := mul_le_mul h.width hd (by positivity) h.g_pos.le
  unfold floorWidth
  linarith [mul_le_mul_of_nonneg_right hm (amp_pos ℓ).le, mul_pos hp (amp_pos ℓ)]

variable [NeZero q]

def liftCenter (v : ZMod q) : ℝ := -(v.val:ℝ) / (q:ℝ)

def liftTarget (v : ZMod q) (j : ℤ) := (v.val:ℤ) + (q:ℤ)*j

/-- Sample a multiple of the modulus, then an exact decomposition. -/
def core (h : Radix q b n g ℓ) (v : ZMod q) : PMF (ZV (n+1)) :=
  (scalar ((floorWidth_ge _).trans h.lift_width) (liftCenter v)).bind fun j ↦
    Digits.draw b g n h.digits (liftTarget v j)

theorem liftTarget_mod (v : ZMod q) (j : ℤ) : (liftTarget v j : ZMod q) = v := by
  simp [liftTarget]

theorem liftTarget_injective (v : ZMod q) : Function.Injective (liftTarget v) := by
  intro i j h
  exact mul_left_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast NeZero.ne q) (add_left_cancel h)

theorem liftTarget_exists (v : ZMod q) (r : ℤ) (e : (r : ZMod q) = v) :
    ∃ j, r = liftTarget v j := by
  have he : ((v.val:ℤ) : ZMod q) = (r : ZMod q) := by simp [e]
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  exact ⟨j, by unfold liftTarget; rw [← hj]; abel⟩

theorem lift_exponent (h : Radix q b n g ℓ) (v : ZMod q) (j : ℤ) (r : ℝ) :
    ((j:ℝ)-liftCenter v)^2 / liftWidth q b n g ^ 2 +
      (r - (liftTarget v j:ℝ)^2 / norm b n) / g^2 = r / g^2 := by
  unfold liftCenter liftTarget liftWidth
  rw [div_pow, mul_pow, Real.sq_sqrt (norm_pos b n).le]
  push_cast
  have hq : (0:ℝ) < q := by exact_mod_cast (NeZero.pos q)
  have hn := norm_pos b n
  have hg := h.g_pos
  field_simp
  ring

theorem core_law (h : Radix q b n g ℓ) :
    Balanced ℓ (n+1) h.core (fun z ↦ (total b z : ZMod q))
      (fun z ↦ rho (sq (realV z) / g^2)) := by
  obtain ⟨d, hd, ht, hl⟩ := draw_law h.g_pos h.digits
  have hw : 0 < liftWidth q b n g := by linarith [h.lift_width, floorWidth_ge ℓ]
  refine ⟨ENNReal.ofReal (liftWidth q b n g)*d,
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hw).ne' hd.ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht, fun v z ↦ ?_⟩
  have zero (i : ℤ) (hi : total b z ≠ liftTarget v i) :
      Digits.draw b g n h.digits (liftTarget v i) z = 0 := by
    have l := hl (liftTarget v i) z
    rw [ite_eq_right hi] at l
    exact (mul_eq_zero.mp l.eq_zero).resolve_right hd.ne'
  rw [core, PMF.bind_apply]
  split_ifs with hz
  · obtain ⟨j, hj⟩ := liftTarget_exists v _ hz
    rw [tsum_eq_single j, mul_mul_mul_comm]
    · have l := (scalar_law h.lift_width (liftCenter v) j).mul (hl (liftTarget v j) z)
      rw [ite_eq_left hj, ← rho_add, h.lift_exponent, Nat.add_comm 1] at l
      exact l
    · intro i hi
      rw [zero i (fun he ↦ hi (liftTarget_injective v (he.symm.trans hj))), mul_zero]
  · rw [tsum_eq_zero_iff.mpr, zero_mul]
    · exact Band.zero _
    · intro i
      rw [zero i (fun he ↦ hz (by simp only [he, liftTarget_mod])), mul_zero]

end Radix

end
end SigabaNeo.Lattices.Trapdoor.MP12

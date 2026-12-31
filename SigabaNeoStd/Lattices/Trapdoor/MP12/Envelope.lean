import SigabaNeoStd.Lattices.Trapdoor.MP12.SamplePre

/-!
# Bounded displacements of a wide spherical Gaussian

For broad perturbations, a short right inverse of the syndrome suffices.
This estimate permits a displacement depending on every input coordinate.
The one-dimensional upper and lower weights differ by at most four
times the displacement in total mass: split the integers into two rays
and shift the upper sum along each ray. The product bound does not pay
for the number of possible displacements.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

open Cslib.Probability

namespace Wide

variable {m B : ℕ} {s δ : ℝ}

def atRadius (s : ℝ) (r : ℕ) := rho ((r:ℝ)^2 / s^2)
def low (s : ℝ) (B : ℕ) (z : ℤ) := atRadius s (z.natAbs+B)
def high (s : ℝ) (B : ℕ) (z : ℤ) := atRadius s (z.natAbs-B)

theorem radius_anti (s : ℝ) : Antitone (atRadius s) := by
  intro i j h
  apply rho_anti
  gcongr

theorem between {x y : ℤ} (h : (y-x).natAbs ≤ B) :
    low s B x ≤ rho ((y:ℝ)^2 / s^2) ∧ rho ((y:ℝ)^2 / s^2) ≤ high s B x := by
  have he : rho ((y:ℝ)^2 / s^2) = atRadius s y.natAbs := by
    simp [atRadius]
  rw [he]
  exact ⟨radius_anti s (by omega), radius_anti s (by omega)⟩

private theorem ray (s : ℝ) (B t : ℕ) :
    (∑' i : ℕ, atRadius s (i+t-B)) ≤
      ↑(2*B : ℕ) + ∑' i : ℕ, atRadius s (i+t+B) := by
  let f := fun i : ℕ ↦ atRadius s (i+t-B)
  rw [← Summable.sum_add_tsum_nat_add' (f := f) (k := 2*B) CompleteLattice.summable]
  refine add_le_add ?_ (le_of_eq (tsum_congr fun i ↦ ?_))
  · exact (Finset.sum_le_sum (g := fun _ ↦ (1:ℝ≥0∞)) fun _ _ ↦
      rho_le_one (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by simp)
  · unfold f
    rw [show i+2*B+t-B = i+t+B by omega]

theorem high_le (s : ℝ) (B : ℕ) :
    (∑' z, high s B z) ≤ (∑' z, low s B z) + ↑(4*B : ℕ) := by
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable,
    tsum_of_nat_of_neg_add_one (f := low s B) CompleteLattice.summable CompleteLattice.summable]
  have e (n : ℕ) : (-(↑n+1) : ℤ).natAbs = n+1 := by omega
  simp only [high, low, e, Int.natAbs_natCast]
  have a := ray s B 0
  simp only [add_zero] at a
  refine (add_le_add a (ray s B 1)).trans_eq ?_
  push_cast
  ring

theorem low_finite (hs : 7 ≤ s) (B : ℕ) : (∑' z, low s B z) < ⊤ := by
  refine lt_of_le_of_lt (tsum_le_tsum ?_) (scalar_finite hs 0)
  intro z
  simp only [sub_zero]
  exact (between (s := s) (x := z) (y := z) (B := B) (by simp)).1

theorem low_pos (s : ℝ) (B : ℕ) : 0 < ∑' z, low s B z :=
  lt_of_lt_of_le (rho_pos _) (le_tsum (low s B) 0)

theorem mass_floor (hs : 7 ≤ s) (B : ℕ) :
    ENNReal.ofReal (s/2) ≤ ∑' z, high s B z := by
  have h : floorWidth 0 ≤ s := by simpa [floorWidth, amp] using hs
  calc
    _ ≤ ENNReal.ofReal s * lower 0 ^ 1 := by
      rw [pow_one, lower, ← ENNReal.ofReal_mul (by linarith : 0 ≤ s)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [ε_small 0])
    _ ≤ scalarMass s 0 := (scalar_band h 0).1
    _ ≤ _ := by
      apply tsum_le_tsum
      intro z
      simp only [sub_zero]
      exact (between (s := s) (x := z) (y := z) (B := B) (by simp)).2

theorem mass_ratio (hs : 7 ≤ s) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hB : 8 * (B:ℝ) ≤ δ * s) :
    ENNReal.ofReal (1-δ) * (∑' z, high s B z) ≤ ∑' z, low s B z := by
  have ht := low_finite hs B
  have ht' : (∑' z, high s B z) ≠ ⊤ := (lt_of_le_of_lt (high_le s B)
    (ENNReal.add_lt_top.mpr ⟨ht, ENNReal.natCast_lt_top _⟩)).ne
  have hl := ENNReal.toReal_mono ht' (mass_floor hs B)
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ s/2)] at hl
  have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht.ne, ENNReal.natCast_ne_top _⟩)
    (high_le s B)
  rw [ENNReal.toReal_add ht.ne (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast] at hu
  push_cast at hu
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht') ht.ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-δ)]
  linarith [mul_le_mul_of_nonneg_left hl hd]

def floorLaw (m B : ℕ) (s : ℝ) (hs : 7 ≤ s) : PMF (ZV m) :=
  PMF.normalize (fun z ↦ ∏ i, low s B (z i))
    (by rw [tsum_pi_prod]; exact (ENNReal.pow_pos (low_pos _ _) _).ne')
    (by rw [tsum_pi_prod]; exact (ENNReal.pow_lt_top (low_finite hs B)).ne)

/-- A fixed displacement budget works even if no two input vectors have
the same displacement, and even if the map is many-to-one. -/
theorem close_floor (hs : 7 ≤ s) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hB : 8 * (B:ℝ) ≤ δ * s) (p : PMF (ZV m)) (f : ZV m → ZV m) (c : ℝ≥0∞)
    (hw : ∀ z, p z * c = rho (sq (realV (f z))/s^2))
    (hb : ∀ z i, (f z i - z i).natAbs ≤ B) :
    CloseTo p (floorLaw m B s hs) (ENNReal.ofReal (m*δ)) := by
  have e (z : ZV m) :
      (∏ i, low s B (z i)) ≤ p z * c ∧ p z * c ≤ ∏ i, high s B (z i) := by
    rw [hw, sq, Finset.sum_div, rho_sum]
    exact ⟨Finset.prod_le_prod fun i _ ↦ (between (hb z i)).1,
           Finset.prod_le_prod fun i _ ↦ (between (hb z i)).2⟩
  have hu := tsum_le_tsum fun z ↦ (e z).2
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul, tsum_pi_prod] at hu
  have hpow : ENNReal.ofReal (1-(m:ℝ)*δ) * c ≤ (∑' z, low s B z)^m := by
    have h : 1-(m:ℝ)*δ ≤ (1-δ)^m := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -δ by linarith) m
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h) hu).trans ?_
    rw [ENNReal.ofReal_pow (by linarith : 0 ≤ 1-δ), ← mul_pow]
    exact pow_le_pow_left' (mass_ratio hs hd hd' hB) _
  have hp := (ENNReal.pow_pos (low_pos s B) m).ne'
  have ht := (ENNReal.pow_lt_top (n := m) (low_finite hs B)).ne
  have hc : c ≠ 0 := by
    have hl := tsum_le_tsum fun z ↦ (e z).1
    rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul, tsum_pi_prod] at hl
    exact ne_of_gt (lt_of_lt_of_le (ENNReal.pow_pos (low_pos s B) m) hl)
  have hf : c ≠ ⊤ := (lt_of_le_of_lt hu (ENNReal.pow_lt_top
    (lt_of_le_of_lt (high_le s B) (ENNReal.add_lt_top.mpr
      ⟨low_finite hs B, ENNReal.natCast_lt_top _⟩)))).ne
  apply CloseTo.of_le_apply (by positivity)
  intro z
  apply (ENNReal.mul_le_mul_iff_left hc hf).mp
  rw [mul_right_comm]
  refine (mul_le_mul' hpow le_rfl).trans ?_
  rw [floorLaw, PMF.normalize_apply, tsum_pi_prod, mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel hp ht, mul_one]
  exact (e z).1

end Wide

end
end SigabaNeo.Lattices.Trapdoor.MP12

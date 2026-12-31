import SigabaNeoStd.Lattices.Trapdoor.MP12.Scalar

/-!
# Gaussian digits for an exact integer sum

The digit at position i has positional weight b^i. Draw the most significant
digit first, and recompute the integer remainder exactly. Conditional
exponents telescope, leaving one scalar normalizer per random digit.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

variable {ℓ : ℕ}

namespace Digits

variable {b n q : ℕ} {g : ℝ}

/-- Squared length of the gadget (1,b,...,b^i). -/
def norm (b : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => norm b i + ((b:ℝ)^(i+1))^2

theorem norm_ge (b i : ℕ) : ((b:ℝ)^i)^2 ≤ norm b i := by
  induction i with
  | zero => simp [norm]
  | succ i ih => rw [norm]; linarith [sq_nonneg ((b:ℝ)^i)]

theorem one_le_norm (b i : ℕ) : 1 ≤ norm b i := by
  induction i with
  | zero => rw [norm]
  | succ i ih => rw [norm]; linarith [sq_nonneg ((b:ℝ)^(i+1))]

theorem norm_pos (b i : ℕ) : 0 < norm b i := zero_lt_one.trans_le (one_le_norm b i)

theorem norm_succ (b i : ℕ) : norm b (i+1) = 1 + (b:ℝ)^2 * norm b i := by
  induction i with
  | zero => simp [norm]
  | succ i ih =>
    conv_lhs => rw [norm, ih, pow_succ _ (i+1)]
    conv_rhs => rw [norm]
    ring

def width (b : ℕ) (g : ℝ) (i : ℕ) := g * Real.sqrt (norm b i / norm b (i+1))

def center (b i : ℕ) (h : ℤ) := (h:ℝ) * (b:ℝ)^(i+1) / norm b (i+1)

def total (b : ℕ) {k : ℕ} (x : ZV k) : ℤ := ∑ i, (b:ℤ)^i.val * x i

def remaining (b i : ℕ) (h j : ℤ) := h - (b:ℤ)^(i+1)*j

def wide (ℓ b : ℕ) (g : ℝ) (n : ℕ) := ∀ i < n, floorWidth ℓ ≤ width b g i

theorem wide.init (hw : wide ℓ b g (n+1)) : wide ℓ b g n :=
  fun i hi ↦ hw i (Nat.lt_succ_of_lt hi)

theorem width_sq (b : ℕ) (g : ℝ) (i : ℕ) :
    width b g i ^ 2 = g^2 * (norm b i / norm b (i+1)) := by
  rw [width, mul_pow, Real.sq_sqrt (div_pos (norm_pos b i) (norm_pos b _)).le]

theorem wide_of (hb : 2 ≤ b) (hg : 8*(b:ℝ)*amp ℓ ≤ g) (n : ℕ) : wide ℓ b g n := by
  intro i _
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hg' : 0 ≤ g := le_trans (mul_nonneg (by positivity) (amp_pos _).le) hg
  have h : floorWidth ℓ ^ 2 ≤ width b g i ^ 2 := by
    rw [width_sq, ← mul_div_assoc, le_div_iff₀ (norm_pos b _), norm_succ]
    have a : floorWidth ℓ ^ 2 * (1+(b:ℝ)^2) ≤ g^2 := by
      have h1 : 49 * (1+(b:ℝ)^2) ≤ (8*(b:ℝ))^2 := by nlinarith
      have h2 := pow_le_pow_left₀ (mul_nonneg (by positivity) (amp_pos _).le) hg 2
      unfold floorWidth
      linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (amp ℓ))]
    linarith [mul_le_mul_of_nonneg_right a (norm_pos b i).le,
      mul_le_mul_of_nonneg_left (one_le_norm b i) (sq_nonneg (floorWidth ℓ))]
  have : 0 ≤ width b g i := mul_nonneg hg' (Real.sqrt_nonneg _)
  nlinarith

/-- The bottom digit is the exact remainder and consumes no randomness. -/
def draw (b : ℕ) (g : ℝ) : ∀ n, wide ℓ b g n → ℤ → PMF (ZV (n+1))
  | 0, _, h => PMF.pure (fun _ ↦ h)
  | i+1, hw, h =>
    (scalar ((floorWidth_ge _).trans (hw i (Nat.lt_succ_self _))) (center b i h)).bind fun j ↦
      (draw b g i hw.init (remaining b i h j)).map fun z ↦ Fin.snoc z j

theorem draw_succ (hw : wide ℓ b g (n+1)) (h : ℤ) (z : ZV (n+1+1)) :
    draw b g (n+1) hw h z =
      scalar ((floorWidth_ge _).trans (hw n (Nat.lt_succ_self _))) (center b n h) (z (Fin.last _)) *
      draw b g n hw.init (remaining b n h (z (Fin.last _))) (Fin.init z) := by
  rw [draw, PMF.bind_apply, tsum_eq_single (z (Fin.last _))]
  · rw [PMF.map_apply, tsum_eq_single (Fin.init z)]
    · simp
    · intro y hy
      rw [ite_eq_right]
      intro he
      apply hy
      rw [he, Fin.init_snoc]
  · intro j hj
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y
    rw [ite_eq_right]
    intro he
    apply hj
    rw [he, Fin.snoc_last]

theorem step_exponent (hg : 0 < g) (b i : ℕ) (h j : ℤ) (r : ℝ) :
    ((j:ℝ) - center b i h)^2 / width b g i^2 +
      (r - (remaining b i h j:ℝ)^2 / norm b i) / g^2 =
    (r + (j:ℝ)^2 - (h:ℝ)^2 / norm b (i+1)) / g^2 := by
  rw [width_sq, center, remaining]
  push_cast
  have hn := norm_pos b i
  have hi := norm_pos b (i+1)
  field_simp
  rw [show norm b (i+1) = norm b i + ((b:ℝ)^(i+1))^2 by rfl]
  ring

/-- The common factor is independent of the integer to be decomposed. -/
theorem draw_law (hg : 0 < g) (hw : wide ℓ b g n) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d < ⊤ ∧ ∀ h z, Band ℓ n (draw b g n hw h z * d)
      (if total b z = h then rho ((sq (realV z) - (h:ℝ)^2 / norm b n) / g^2) else 0) := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, ENNReal.one_lt_top, fun h z ↦ ?_⟩
    have e : z = (fun _ ↦ h) ↔ z 0 = h := by simp [funext_iff]
    by_cases hz : z 0 = h <;> simp [draw, PMF.pure_apply, e, total, norm, realV, sq, Band, hz]
  | succ i ih =>
    obtain ⟨d, hd, ht, hl⟩ := ih hw.init
    have hs := hw i (Nat.lt_succ_self _)
    refine ⟨ENNReal.ofReal (width b g i) * d,
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith [floorWidth_ge ℓ] : 0 < width b g i)).ne' hd.ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht, fun h z ↦ ?_⟩
    let j := z (Fin.last _)
    have e : total b z = h ↔ total b (Fin.init z) = remaining b i h j := by
      unfold total remaining
      rw [Fin.sum_univ_castSucc, eq_sub_iff_add_eq]
      rfl
    have l := (scalar_law hs (center b i h) j).mul (hl (remaining b i h j) (Fin.init z))
    rw [draw_succ, mul_mul_mul_comm]
    simp only [e]
    rw [add_comm 1] at l
    split_ifs with hz
    · rw [ite_eq_left hz, ← rho_add, step_exponent hg] at l
      have he : sq (realV z) = sq (realV (Fin.init z)) + (j:ℝ)^2 := by
        rw [sq, Fin.sum_univ_castSucc]
        rfl
      rw [he]
      exact l
    · rw [ite_eq_right hz, mul_zero] at l
      exact l

end Digits

end
end SigabaNeo.Lattices.Trapdoor.MP12

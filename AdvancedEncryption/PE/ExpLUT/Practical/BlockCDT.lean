import PE.ExpLUT.Practical.CDT

/-!
The wide integer CDT uses a bin word, a uniform offset word and an
acceptance word. Compute the exact law of bounded independent retries.
The TV expression only sums over finite outputs, including abort.
-/

namespace AdvancedEncryption.ExpLUT.Practical.CDT.Block

open Cslib.Probability
open scoped ENNReal
noncomputable section

abbrev Coins (k : ℕ) := Fin (2^k) × Fin (2^k) × Fin (2^k)

structure Config (c : ℕ) where
  weights : Weights (c : ℤ) c
  base : ℤ
  shift : ℕ
  /-- Point weights in the same units as the block maxima. -/
  mass : ℤ → ℕ

variable {c : ℕ} (C : Config c) (k : ℕ)

/-- The extra final bin can have zero mass for an even number of bins.
The offset word is reduced by the power-of-two block length. -/
def attempt (u : Coins k) : Option ℤ :=
  let i := C.weights.findBin k u.1
  let step := 2 ^ C.shift
  let offset := i / 2 * (step : ℕ) + (u.2.1.val % step : ℕ)
  let z := if i % 2 = 0 then C.base - offset else C.base + 1 + offset
  if C.shift = 0 ∨ C.weights.w i * u.2.2.val / 2^k < C.mass z then some z else none

def trial : PMF (Option ℤ) := (PMF.uniformOfFintype (Coins k)).map (attempt C k)

def count (z : Option ℤ) : ℝ≥0∞ :=
  ((Finset.univ.filter fun u => z = attempt C k u).card : ℝ≥0∞) / Fintype.card (Coins k)

theorem trial_apply (z : Option ℤ) : trial C k z = count C k z := by
  rw [trial, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, count, div_eq_mul_inv]

def retry : ℕ → PMF (Option ℤ)
  | 0 => PMF.pure none
  | r+1 => (trial C k).bind fun z => match z with
    | none => retry r
    | some x => PMF.pure (some x)

theorem abort (r : ℕ) : retry C k r none = count C k none ^ r := by
  induction r with
  | zero => simp [retry]
  | succ r ih =>
    rw [retry, PMF.bind_apply, tsum_eq_single none]
    · simp [trial_apply, ih, pow_succ']
    · intro y hy
      cases y <;> simp_all

def multiplier (r : ℕ) := ∑ i ∈ Finset.range r, count C k none ^ i

theorem accepted (r : ℕ) (x : ℤ) :
    retry C k r (some x) = count C k (some x) * multiplier C k r := by
  induction r with
  | zero => simp [retry, multiplier]
  | succ r ih =>
    rw [retry, PMF.bind_apply, tsum_eq_sum (s := {none, some x})]
    · simp only [Finset.sum_insert (by simp : (none : Option ℤ) ∉ ({some x} : Finset _)),
        Finset.sum_singleton, PMF.pure_apply_self, mul_one, trial_apply, ih, multiplier]
      rw [Finset.sum_range_succ', pow_zero]
      simp_rw [pow_succ', ← Finset.mul_sum]
      ring
    · intro y hy
      cases y with
      | none => simp at hy
      | some y =>
        simp at hy
        simp [PMF.pure_apply, Ne.symm hy]

def outputs := Finset.univ.image (attempt C k)

def law (r : ℕ) : Option ℤ → ℝ≥0∞
  | none => count C k none ^ r
  | some z => count C k (some z) * multiplier C k r

/-- Exact positive-part TV, evaluated from counts on one triple of
uniform words. This includes both out-of-window bias and the retry cap. -/
def distance (r : ℕ) (μ : PMF ℤ) :=
  ∑ z ∈ insert none (outputs C k), (law C k r z - μ.map some z)

theorem tv_iff (r : ℕ) (μ : PMF ℤ) (δ : ℝ≥0∞) :
    CloseTo (retry C k r) (μ.map some) δ ↔ distance C k r μ ≤ δ := by
  have eq : ∀ z, retry C k r z = law C k r z := by
    rintro (_ | x)
    · exact abort C k r
    · exact accepted C k r x
  rw [closeTo_iff_tsum_tsub_le]
  simp_rw [eq]
  rw [tsum_eq_sum (s := insert none (outputs C k)) ?_]
  · rfl
  intro z hz
  cases z with
  | none => simp at hz
  | some x =>
    have h : (Finset.univ.filter fun u => some x = attempt C k u) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      exact hz (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨u, Finset.mem_univ _, (Finset.mem_filter.mp hu).2.symm⟩))
    simp [law, count, h]

theorem gaussian_tv {s : ℝ} (hs : 0 < s) (a : ℤ) (f r : ℕ) :
    CloseTo (retry C k r) ((roundIdeal hs a f).map some)
      (distance C k r (roundIdeal hs a f)) :=
  (tv_iff C k r _ _).2 le_rfl

end
end AdvancedEncryption.ExpLUT.Practical.CDT.Block

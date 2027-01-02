import SigabaNeoStd.Lattices.GPU.Trapdoor.Refine.Series
import Mathlib.Algebra.Order.Chebyshev

/-!
# Rounded iterates and the tail word of the CUDA refinement

`advance_kernel` in `cuda/perturb.cuh` replaces `w` by `⌊2^208 (H w)⌋ / 2^208` in every
coordinate. `Rounded H v ε w` records such a recurrence with any rounding error `ε`.
The iterates stay within `2 ε` of the exact powers in the supremum norm. The dot
products with `v` therefore drift by at most `2 ε ‖v‖₁` each.

`contract` mirrors `sigaba::mp12::contract`, which rounds `x f / 2^36` up, and `tailWord`
is the sequence of tail words kept in `Work::bound`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Matrix
open SigabaNeo.Lattices.Trapdoor

variable {n : ℕ}

/-- A recurrence `w (j+1) ≈ H (w j)` from `w 0 = v` with coordinate error at most `ε`. -/
structure Rounded (H : Matrix (Fin n) (Fin n) ℝ) (v : MP12.RV n) (ε : ℝ)
    (w : ℕ → MP12.RV n) : Prop where
  zero : w 0 = v
  step : ∀ j i, |w (j+1) i - (H *ᵥ w j) i| ≤ ε

/-- The recurrence of the kernel: round every coordinate down to a multiple of `1/D`. -/
noncomputable def floorIterates (H : Matrix (Fin n) (Fin n) ℝ) (v : MP12.RV n) (D : ℝ) :
    ℕ → MP12.RV n
  | 0 => v
  | j+1 => fun i ↦ ⌊D * (H *ᵥ floorIterates H v D j) i⌋ / D

theorem floorIterates_rounded (H : Matrix (Fin n) (Fin n) ℝ) (v : MP12.RV n) {D : ℝ}
    (hD : 0 < D) : Rounded H v (1/D) (floorIterates H v D) where
  zero := rfl
  step j i := by
    set x := (H *ᵥ floorIterates H v D j) i
    have a := Int.floor_le (D * x)
    have b := Int.lt_floor_add_one (D * x)
    have e : floorIterates H v D (j+1) i = ⌊D * x⌋ / D := rfl
    rw [e, abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, ← add_div, le_div_iff₀ hD]
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hD]
      have p : 0 < 1/D := by positivity
      nlinarith

namespace Rounded

variable {H : Matrix (Fin n) (Fin n) ℝ} {r ε : ℝ} {v : MP12.RV n} {w : ℕ → MP12.RV n}

/-- The iterates stay within `2 ε` of the exact powers. -/
theorem error (hw : Rounded H v ε w) (h : Contraction H r) (j : ℕ) (i : Fin n) :
    |w j i - ((H^j) *ᵥ v) i| ≤ 2 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hw.step 0 i)
  induction j generalizing i with
  | zero => simp [hw.zero, hε]
  | succ j ih =>
    have e : (H^(j+1)) *ᵥ v = H *ᵥ ((H^j) *ᵥ v) := by rw [pow_succ', mulVec_mulVec]
    have d : (H *ᵥ (w j - (H^j) *ᵥ v)) i = (H *ᵥ w j) i - (H *ᵥ ((H^j) *ᵥ v)) i := by
      rw [mulVec_sub]
      rfl
    have s := abs_le.mp (h.sup_le (x := w j - (H^j) *ᵥ v) (M := 2*ε) (fun l ↦ ih l) i)
    have t := abs_le.mp (hw.step j i)
    have p := mul_nonneg (sub_nonneg.mpr h.half) hε
    rw [e, abs_le]
    rw [d] at s
    constructor <;> linarith [s.1, s.2, t.1, t.2]

/-- No coordinate grows beyond the first vector by more than `2 ε`. -/
theorem abs_le (hw : Rounded H v ε w) (h : Contraction H r) {M : ℝ} (hv : ∀ i, |v i| ≤ M)
    (j : ℕ) (i : Fin n) : |w j i| ≤ M + 2 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hw.step 0 i)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hv i)
  induction j generalizing i with
  | zero =>
    rw [hw.zero]
    linarith [hv i]
  | succ j ih =>
    have s := _root_.abs_le.mp (h.sup_le (fun l ↦ ih l) i)
    have t := _root_.abs_le.mp (hw.step j i)
    have p := mul_nonneg (sub_nonneg.mpr h.half) (add_nonneg hM (mul_nonneg zero_le_two hε))
    have q := mul_nonneg h.nonneg hM
    rw [_root_.abs_le]
    constructor <;> nlinarith [s.1, s.2, t.1, t.2]

theorem dot_error (hw : Rounded H v ε w) (h : Contraction H r) (j : ℕ) :
    |v ⬝ᵥ w j - v ⬝ᵥ (H^j) *ᵥ v| ≤ (∑ i, |v i|) * (2 * ε) := by
  rw [← dotProduct_sub]
  calc |v ⬝ᵥ (w j - (H^j) *ᵥ v)| ≤ ∑ i, |v i * (w j - (H^j) *ᵥ v) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |v i| * (2 * ε) := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hw.error h j i) (abs_nonneg _)
    _ = (∑ i, |v i|) * (2 * ε) := (Finset.sum_mul _ _ _).symm

/-- The partial sums drift by one dot-product error for each rounded iterate. -/
theorem sum_error (hw : Rounded H v ε w) (h : Contraction H r) (k : ℕ) :
    |∑ j ∈ Finset.range (k+1), v ⬝ᵥ w j - ∑ j ∈ Finset.range (k+1), v ⬝ᵥ (H^j) *ᵥ v| ≤
      k * ((∑ i, |v i|) * (2 * ε)) := by
  induction k with
  | zero => simp [hw.zero]
  | succ k ih =>
    have a := _root_.abs_le.mp ih
    have b := _root_.abs_le.mp (hw.dot_error h (k+1))
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (k+1), _root_.abs_le]
    push_cast
    constructor <;> linarith [a.1, a.2, b.1, b.2]

end Rounded

/-- The sum of absolute values of a vector with at most `2^16` coordinates and squared
norm at most `2^86` is at most `2^51`. -/
theorem abs_sum_le (hn : n ≤ 2^16) {v : MP12.RV n} (hv : MP12.sq v ≤ 2^86) :
    ∑ i, |v i| ≤ 2^51 := by
  have a : (∑ i, |v i|)^2 ≤ n * MP12.sq v := by
    have t := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |v i|)
    simpa [MP12.sq] using t
  have b : (n : ℝ) * MP12.sq v ≤ 2^16 * 2^86 :=
    mul_le_mul (by exact_mod_cast hn) hv (MP12.sq_nonneg' v) (by positivity)
  exact le_of_abs_le (abs_le_of_sq_le_sq (by linarith [show (2:ℝ)^16 * 2^86 = (2^51)^2 by norm_num])
    (by positivity))

/-- `sigaba::mp12::contract`: the product divided by `2^36`, rounded up. -/
def contract (x f : ℕ) : ℕ := x * f / 2^36 + if x * f % 2^36 = 0 then 0 else 1

theorem le_contract (x f : ℕ) : x * f ≤ contract x f * 2^36 := by
  unfold contract
  split <;> omega

theorem contract_lt (x f : ℕ) : contract x f * 2^36 < x * f + 2^36 := by
  unfold contract
  split <;> omega

/-- The tail word after `k` refinements. The first one doubles the row bound `R`. -/
def tailWord (lo R : ℕ) : ℕ → ℕ
  | 0 => contract lo (2*R)
  | k+1 => contract (tailWord lo R k) R

/-- Rounding up keeps the tail word above `2 lo (R / 2^36)^(k+1)`. -/
theorem tailWord_lower (lo R k : ℕ) :
    2 * lo * R^(k+1) ≤ tailWord lo R k * 2^(36*(k+1)) := by
  induction k with
  | zero =>
    have t := le_contract lo (2*R)
    simp only [tailWord, zero_add, pow_one, Nat.mul_one]
    linarith
  | succ k ih =>
    calc 2 * lo * R^(k+1+1) = 2 * lo * R^(k+1) * R := by ring
      _ ≤ tailWord lo R k * 2^(36*(k+1)) * R := Nat.mul_le_mul_right _ ih
      _ = tailWord lo R k * R * 2^(36*(k+1)) := by ring
      _ ≤ contract (tailWord lo R k) R * 2^36 * 2^(36*(k+1)) :=
          Nat.mul_le_mul_right _ (le_contract _ _)
      _ = tailWord lo R (k+1) * 2^(36*(k+1+1)) := by
          rw [tailWord]
          ring

/-- The rounding adds at most two units to the tail word when `R / 2^36 ≤ 1/2`. -/
theorem tailWord_upper {R : ℕ} (hR : R ≤ 2^35) (lo k : ℕ) :
    tailWord lo R k * 2^(36*(k+1)) ≤ 2 * lo * R^(k+1) + 2 * 2^(36*(k+1)) := by
  induction k with
  | zero =>
    have t := contract_lt lo (2*R)
    simp only [tailWord, zero_add, pow_one, Nat.mul_one]
    linarith
  | succ k ih =>
    have hR' : R * 2 ≤ 2^36 := by omega
    calc tailWord lo R (k+1) * 2^(36*(k+1+1))
        = contract (tailWord lo R k) R * 2^36 * 2^(36*(k+1)) := by
          rw [tailWord]
          ring
      _ ≤ (tailWord lo R k * R + 2^36) * 2^(36*(k+1)) :=
          Nat.mul_le_mul_right _ (contract_lt _ _).le
      _ = tailWord lo R k * 2^(36*(k+1)) * R + 2^36 * 2^(36*(k+1)) := by ring
      _ ≤ (2 * lo * R^(k+1) + 2 * 2^(36*(k+1))) * R + 2^36 * 2^(36*(k+1)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = 2 * lo * R^(k+1+1) + R * 2 * 2^(36*(k+1)) + 2^36 * 2^(36*(k+1)) := by ring
      _ ≤ 2 * lo * R^(k+1+1) + 2^36 * 2^(36*(k+1)) + 2^36 * 2^(36*(k+1)) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hR') _) _
      _ = 2 * lo * R^(k+1+1) + 2 * 2^(36*(k+1+1)) := by ring

/-- The lower bound for the tail word in Q32.224 units of the real line. -/
theorem tailWord_real (lo R k : ℕ) :
    2 * ((lo : ℝ) / 2^224) * ((R : ℝ) / 2^36)^(k+1) ≤ (tailWord lo R k : ℝ) / 2^224 := by
  have t : ((2 * lo * R^(k+1) : ℕ) : ℝ) ≤ ((tailWord lo R k * 2^(36*(k+1)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (tailWord_lower lo R k)
  push_cast at t
  rw [div_pow, ← pow_mul, ← sub_nonneg]
  have e : (tailWord lo R k : ℝ) / 2^224 - 2 * ((lo : ℝ) / 2^224) * ((R : ℝ)^(k+1) / 2^(36*(k+1))) =
      (tailWord lo R k * 2^(36*(k+1)) - 2 * lo * R^(k+1)) / (2^224 * 2^(36*(k+1))) := by
    field_simp
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

end SigabaNeo.Lattices.GPU.Trapdoor

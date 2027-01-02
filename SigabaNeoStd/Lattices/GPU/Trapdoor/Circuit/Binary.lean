import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Mask
import SigabaNeoStd.Lattices.GPU.Trapdoor.Normal

/-!
# Directed 53-bit rounding in the NAND comparator

The working representation is an unsigned integer with a public binary
point. It covers every exponent in `Double.InRange`. Exact products
have twice the width. After propagation of the leading bit, clearing the
low bits implements the same spacing as `Double.ulp`. The smaller scale
can then be restored with an exact shift.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary

open Double
open SigabaNeo.Fixed.Unsigned (Word Context)

set_option exponentiation.threshold 2400

abbrev Value (C : Context) := Word C 1152
abbrev Wide (C : Context) := Word C 2304
variable {C : Context} {r : C.Input} {x y : ℝ}

def Has (r : C.Input) (v : Value C) (x : ℝ) := ((v.bits r).toNat : ℝ) = x * 2^576
def Exact (r : C.Input) (v : Wide C) (x : ℝ) := ((v.bits r).toNat : ℝ) = x * 2^1152

def round (up : Bool) (v : Wide C) : Value C := (align up v).slice 576 1152

private theorem ceil_bias (n d : ℕ) (hd : 0 < d) :
    ⌈(n:ℝ)/d⌉ = (↑((n+(d-1))/d) : ℤ) := by
  have e : (0:ℝ) < d := by exact_mod_cast hd
  let a := n+(d-1)
  have h1 : a/d*d < n+d := (Nat.div_mul_le_self a d).trans_lt (by unfold a; omega)
  have h2 : n ≤ a/d*d := by have := Nat.lt_div_mul_add (a := a) hd; unfold a at *; omega
  rw [Int.ceil_eq_iff, lt_div_iff₀ e, div_le_iff₀ e, Int.cast_natCast,
    sub_mul, one_mul, sub_lt_iff_lt_add]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

private theorem aligned_real {n k : ℕ} (h : (n : ℝ) = x * 2^1152)
    (e : (2:ℝ)^k = ulp x * 2^1152) (u : Bool) :
    (aligned u n k : ℝ) = (if u then up x else down x) * 2^1152 := by
  have v : x / ulp x = (n : ℝ) / (2^k : ℕ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, h, e, mul_div_mul_right _ _ (by positivity)]
  cases u
  · simp only [aligned, Bool.false_eq_true, ↓reduceIte, down, v,
      ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ (n:ℝ)/(2^k : ℕ)), Nat.floor_div_eq_div]
    simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, e]
  · simp only [aligned, ↓reduceIte, up, v, ceil_bias n (2^k) (by positivity)]
    simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, e]

/-- Spacing in units of a fixed binary point for normal-range operands. -/
theorem spacing (hl : 1/2^512 ≤ x) (hu : x ≤ 2^512) (n : ℕ) (hn : 564 ≤ n) :
    ∃ k : ℕ, n-564 ≤ k ∧ k ≤ n+460 ∧ (2:ℝ)^k = ulp x * 2^n := by
  have hx := (by positivity : (0:ℝ) < 1/2^512).trans_le hl
  have min : (2:ℝ)^(-512:ℤ) ≤ x := by rw [zpow_neg, ← one_div]; exact hl
  have max : x ≤ (2:ℝ)^(512:ℤ) := hu
  have lo := Int.log_mono_right (b := 2) (by positivity) min
  have hi := Int.log_mono_right (b := 2) hx max
  have log (z : ℤ) : Int.log 2 ((2:ℝ)^z) = z := by
    simpa only [Nat.cast_ofNat] using Int.log_zpow (R := ℝ) (by decide : 1 < 2) z
  rw [log] at lo hi
  let k := (Int.log 2 x - 52 + n).toNat
  refine ⟨k,by unfold k; omega,by unfold k; omega,?_⟩
  rw [ulp, ← zpow_natCast, show (k:ℤ) = Int.log 2 x - 52 + n by unfold k; omega,
    zpow_add₀ (by norm_num),zpow_natCast]

private theorem scale {n : ℕ} (h : (n : ℝ) = x * 2^1152) (hl : 1/2^512 ≤ x)
    (hu : x ≤ 2^512) :
    ∃ k : ℕ, 576 ≤ k ∧ k ≤ 1612 ∧ (2:ℝ)^k = ulp x * 2^1152 ∧
      2^k ≤ 2*(n/2^53)+1 ∧ n/2^53 < 2^k := by
  have hx := (by positivity : (0:ℝ) < 1/2^512).trans_le hl
  obtain ⟨k,hk,hk',e⟩ := spacing hl hu 1152 (by decide)
  refine ⟨k,by omega,hk',e,?_,?_⟩
  · have a : 2^k * 2^52 ≤ n := by
      have u : (2:ℝ)^k * 2^52 ≤ n := by
        rw [h, e, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (ulp_le hx) (by positivity)
      exact_mod_cast u
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [hj, pow_succ] at a ⊢
    rw [mul_assoc, show 2 * 2^52 = (2:ℕ)^53 by decide] at a
    have e' : 2^j ≤ n / 2^53 := (Nat.le_div_iff_mul_le (by positivity)).mpr a
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ e') (Nat.le_succ _)
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    have u : (n:ℝ) < 2^k * 2^53 := by
      rw [h, e, mul_right_comm (ulp x)]
      exact mul_lt_mul_of_pos_right (lt_ulp x) (by positivity)
    exact_mod_cast u

private theorem aligned_lt (n k : ℕ) (u : Bool) : aligned u n k ≤ n+(2^k-1) :=
  (Nat.div_mul_le_self _ _).trans (by split <;> omega)

theorem round_eq {v : Wide C} (u : Bool) (h : Exact r v x) (hx : InRange x) :
    Has r (round u v) (if u then up x else down x) := by
  unfold Has round
  rw [slice_nat]
  unfold Exact at h
  rcases hx with rfl | ⟨hl,hu⟩
  · have e : (v.bits r).toNat = 0 := by simpa using h
    rw [align_eq (k := 0) _ (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide), e]
    cases u <;> simp [aligned]
  obtain ⟨k,hk,hk',he,hlo,hhi⟩ := scale h hl hu
  let n := (v.bits r).toNat
  have hw : n + (2^k-1) < 2^1728 := by
    have h1 : n / 2^53 < 2^1612 := hhi.trans_le (Nat.pow_le_pow_right (by decide) hk')
    have h2 : 2^k ≤ 2^1612 := Nat.pow_le_pow_right (by decide) hk'
    omega
  have hr := (aligned_lt n k u).trans_lt hw
  have hfit : aligned u n k / 2^576 < 2^1152 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr hr
  rw [align_eq u hlo hhi (hw.trans (by decide)), Nat.mod_eq_of_lt hfit]
  have hd : 2^576 ∣ aligned u n k :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 hk) _
  have ee : ((aligned u n k / 2^576:ℕ):ℝ) * 2^576 = aligned u n k :=
    by exact_mod_cast Nat.div_mul_cancel hd
  rw [aligned_real h he u, show (2:ℝ)^1152 = 2^576 * 2^576 by rw [← pow_add], ← mul_assoc] at ee
  exact mul_right_cancel₀ (by positivity : (2:ℝ)^576 ≠ 0) ee

end SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary

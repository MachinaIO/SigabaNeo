import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRadixColumn
import SigabaNeoStd.Lattices.GPU.Trapdoor.Ranges

/-!
# Integer guards and accumulator sizes on reachable columns of any radix

`sample_g` rejects a positional digit or a last remainder whose magnitude
exceeds `64 G`. Neither test can fail after a successful draw. The signed
accumulator `h` stays below `2^71` and its product with the current weight
below `2^102`, so the 128-bit updates are exact.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.RadixTrace

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream Geometric
open scoped ENNReal

variable {b n stop i k l : ℕ} {f : Tape} {x j : ℤ} {v : ZMod 2013265921}
  (pr : Radix 2013265921 b n (G b) 0)

/-- The invariant of the accumulator before digit `i` is drawn. -/
def Bounded (b i : ℕ) (x : ℤ) : Prop := |(x:ℝ)| ≤ 32 * G b * Real.sqrt (Digits.norm b i)

/-- `G` in `mp12.cuh`. -/
theorem scale (b : ℕ) : G b = ((2^gLog b : ℕ) : ℝ) := by
  unfold Profile.G gLog
  push_cast
  rfl

theorem gadget_range (b : ℕ) : 16 * gadgetHalf b = 8 * 2^gLog b := by
  rw [gadgetHalf_eq]
  unfold gLog
  ring

/-- A redundant digit lies within `8 G` of zero. -/
theorem extra_bound (h : Draw f stop (extraSlot pr) k (some (j,l))) :
    |j| ≤ 8 * 2^gLog b := by
  have hp := gadget_scale pr.base
  let := hp.ne
  have hj := proposal_support (h.support rfl)
  rw [sub_zero] at hj
  have c : |j| ≤ ((16 * gadgetHalf b : ℕ) : ℤ) := by exact_mod_cast hj
  rw [gadget_range] at c
  exact_mod_cast c

/-- The lift multiplier is small and starts the accumulator invariant. -/
theorem lift_bound (h : Draw f stop (liftSlot pr v) k (some (j,l))) :
    |j| ≤ 16 * liftHalf b n + 1 ∧ Bounded b n (Radix.liftTarget v j) := by
  have hp := lift_scale pr
  let := hp.ne
  have hj := proposal_support (h.support rfl)
  refine ⟨?_,lift_range pr.g_pos v j (hj.trans (by gcongr; exact hp.lower))⟩
  have e : Radix.liftCenter v = -((v.val:ℝ)/2013265921) := by
    unfold Radix.liftCenter
    push_cast
    ring
  have small : (v.val:ℝ) < 2013265921 := by exact_mod_cast v.val_lt
  have lo : (0:ℝ) ≤ v.val := by positivity
  have frac : (v.val:ℝ)/2013265921 < 1 := by
    rw [div_lt_one (by norm_num)]
    exact small
  have pos : 0 ≤ (v.val:ℝ)/2013265921 := by positivity
  rw [e,abs_le] at hj
  have c : |(j:ℝ)| ≤ 16 * liftHalf b n + 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact_mod_cast c

/-- The range test on a sampled digit passes and the invariant descends. -/
theorem digit_bound (hi : i < n) (hx : Bounded b (i+1) x)
    (h : Draw f stop (digitSlot pr i hi x) k (some (j,l))) :
    |j| ≤ 64 * 2^gLog b ∧ Bounded b i (Digits.remaining b i x j) := by
  have hp := digit_scale pr i hi
  let := hp.ne
  have hj := proposal_support (h.support rfl)
  obtain ⟨a,c⟩ := digit_range pr.base pr.g_pos x j (i := i) hx
    (hj.trans (by gcongr; exact hp.lower))
  rw [scale] at a
  exact ⟨by exact_mod_cast a,c⟩

/-- The range test on the last remainder passes. -/
theorem Bounded.last (h : Bounded b 0 x) : |x| ≤ 64 * 2^gLog b := by
  rw [Bounded,scale,Digits.norm,Real.sqrt_one,mul_one] at h
  have c : |(x:ℝ)| ≤ ((64 * 2^gLog b : ℕ) : ℝ) := by
    push_cast at h ⊢
    have : (0:ℝ) ≤ 2^gLog b := by positivity
    linarith
  exact_mod_cast c

theorem Bounded.size (h : Bounded b i x) (hb : 2 ≤ b) (hi : b^i < 2013265921) :
    |x| < 2^71 := by
  have small := normAt_lt hb hi
  have sq : Real.sqrt (Digits.norm b i) < 2^32 := by
    rw [← normAt_eq,Real.sqrt_lt' (by positivity)]
    norm_num
    exact_mod_cast lt_trans small (by norm_num : (2:ℕ)^63 < 18446744073709551616)
  have g := G_le b
  have root := Real.sqrt_nonneg (Digits.norm b i)
  have c : |(x:ℝ)| < 2^71 := by
    calc |(x:ℝ)| ≤ 32 * G b * Real.sqrt (Digits.norm b i) := h
      _ ≤ 32 * 2^34 * Real.sqrt (Digits.norm b i) := by gcongr
      _ < 32 * 2^34 * 2^32 := by gcongr
      _ = 2^71 := by norm_num
  exact_mod_cast c

/-- The numerator `h * weight` of a digit centre fits a signed 128-bit word. -/
theorem Bounded.product (h : Bounded b i x) (hb : 2 ≤ b) (hi : b^i < 2013265921)
    {c : ℕ} (hc : c < 2013265921) : |x * (c:ℤ)| < 2^102 := by
  have a := h.size hb hi
  have c' : (c:ℤ) < 2^31 := by omega
  have c0 : (0:ℤ) ≤ c := by omega
  rw [abs_mul,abs_of_nonneg c0]
  calc |x| * (c:ℤ) ≤ |x| * 2^31 := by gcongr
    _ < 2^71 * 2^31 := by gcongr
    _ = 2^102 := by norm_num

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.RadixTrace

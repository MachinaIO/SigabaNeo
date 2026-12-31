import SigabaNeoStd.Lattices.GPU.Trapdoor.Refine
import SigabaNeoStd.Lattices.GPU.Trapdoor.Gram
import SigabaNeoStd.Lattices.GPU.Trapdoor.Widths

/-!
# The fixed-point bounds passed to the correction comparison

The integer image of a proposed perturbation is a multiple of the input
quantum. Hence a nonzero first term is larger than all rounding losses,
and the Q32.224 accumulator cannot underflow. The upper endpoint includes
both the contracted tail and the 256 units of rounding slack.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open Matrix
open scoped Matrix

namespace Decision

variable {n m : ℕ}

def shift (b : ℕ) := Geometric.gLog b - 4

theorem shift_le (b : ℕ) : shift b ≤ 30 := by
  have h := Geometric.gLog_le b
  unfold shift
  omega

theorem gadgetWidth_eq {b : ℕ} (hb : 2 ≤ b) : gadgetWidth (shift b) = Profile.G b := by
  have h := Nat.clog_pos (by decide : 1 < 2) (lt_min hb (by decide : 1 < 2013265921))
  unfold gadgetWidth shift Geometric.gLog Profile.G
  rw [Nat.add_sub_of_le (by omega)]

theorem proposalWidth_eq {b : ℕ} (hb : 2 ≤ b) : proposalWidth (shift b) = Profile.S b := by
  rw [proposalWidth, gadgetWidth_eq hb, Profile.S]

def firstTerm (v : RV n) : ℝ := SigabaNeo.Lattices.Trapdoor.MP12.sq v / 2^80

def partialSum (H : Matrix (Fin n) (Fin n) ℝ) (v : RV n) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k+1), v ⬝ᵥ floorIterates H v (2^208) j) / 2^80

def word (x : ℝ) : ℕ := ⌊x * 2^224⌋₊

def value (x : ℕ) : ℝ := x / 2^224

theorem value_word {x : ℝ} (hx : 0 ≤ x) : value (word x) ≤ x := by
  rw [value, word, div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

theorem word_cast {x : ℝ} (hx : 0 ≤ x) : (word x : ℝ) = (⌊x*2^224⌋ : ℤ) := by
  rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ x * 2^224), Int.cast_natCast]
  rfl

theorem scaledImage_eq (X : Integral m n) (scale : ℕ) (p : ZV m) :
    scaledImage (realM X) scale (realV p) = (1/2^scale : ℝ) • realV (Xᵀ *ᵥ p) := by
  rw [scaledImage, realM, ← Matrix.transpose_map]
  congr 1
  funext i
  exact ((Int.castRingHom ℝ).map_mulVec Xᵀ p i).symm

theorem nonzero_firstTerm (X : Integral m n) (p : ZV m) {scale : ℕ} (hs : scale ≤ 30) :
    let v := scaledImage (realM X) scale (realV p)
    v = 0 ∨ 1/2^228 ≤ firstTerm v := by
  dsimp only
  rw [scaledImage_eq]
  by_cases hz : Xᵀ *ᵥ p = 0
  · left
    rw [hz, show realV (0 : ZV n) = 0 from funext fun i ↦ by simp [realV], smul_zero]
  right
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have hi' : (1:ℝ) ≤ |realV (Xᵀ *ᵥ p) i| := by
    unfold realV
    exact_mod_cast (Int.one_le_abs hi)
  have hp : (2:ℝ)^scale ≤ 2^30 := pow_le_pow_right₀ (by norm_num) hs
  have hl : (1:ℝ)/2^30 ≤ |((1/2^scale : ℝ) • realV (Xᵀ *ᵥ p)) i| := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
    exact (one_div_le_one_div_of_le (by positivity) hp).trans
      (le_mul_of_one_le_right (by positivity) hi')
  have ht := pow_le_pow_left₀ (by positivity) hl 2
  rw [sq_abs] at ht
  rw [firstTerm, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (ht.trans (Finset.single_le_sum (f := fun j ↦
    (((1/2^scale : ℝ) • realV (Xᵀ *ᵥ p)) j)^2) (fun j _ ↦ sq_nonneg _)
    (Finset.mem_univ i)))
  norm_num

theorem partial_nonneg {H : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} {v : RV n}
    (h : Contraction H r) (hn : n ≤ 2^16) (hd : firstTerm v ≤ 64)
    (hm : v = 0 ∨ 1/2^228 ≤ firstTerm v) {k : ℕ} (hk : k ≤ 224) :
    0 ≤ partialSum H v k := by
  rcases hm with rfl | hm
  · simp [partialSum]
  exact (sub_nonneg.mpr hm).trans (partial_lower h hn hd
    (floorIterates_rounded H v (show (0:ℝ) < 2^208 by positivity)) hk)

theorem tail_bound {R : ℕ} (hr : R ≤ 2^35) (lo k : ℕ) :
    tailWord lo R k * 2^k ≤ lo + 2 * 2^k := by
  induction k with
  | zero =>
    have h1 := contract_lt lo (2*R)
    have h2 := Nat.mul_le_mul_left lo (show 2*R ≤ 2^36 by omega)
    rw [tailWord, pow_zero]
    omega
  | succ k ih =>
    have h1 := contract_lt (tailWord lo R k) R
    have h2 := Nat.mul_le_mul_left (tailWord lo R k) hr
    have h3 : contract (tailWord lo R k) R * 2 ≤ tailWord lo R k + 2 := by omega
    rw [tailWord, pow_succ', ← mul_assoc]
    refine (Nat.mul_le_mul_right _ h3).trans ?_
    rw [Nat.add_mul]
    omega

/-- At the last refinement at most 66 Q32.224 units remain. -/
theorem last_tail {R lo : ℕ} (hr : R ≤ 2^35) (hl : lo ≤ 64 * 2^224) :
    tailWord lo R 224 ≤ 66 := by
  have := tail_bound hr lo 224
  omega

theorem tail_le {R : ℕ} (hr : R ≤ 2^35) (lo k : ℕ) : tailWord lo R k ≤ lo + 2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  rw [Nat.add_mul]
  exact (tail_bound hr _ _).trans (Nat.add_le_add_right
    (Nat.le_mul_of_pos_right _ (by positivity)) _)

structure Bounds where
  lo : ℕ
  hi : ℕ

def endpoints (first partialWord R k : ℕ) : Bounds :=
  ⟨partialWord - 256, partialWord + tailWord first R k + 256⟩

def interval (X : Integral m n) (scale : ℕ) (p : ZV m) (k : ℕ) : Bounds :=
  let v := scaledImage (realM X) scale (realV p)
  endpoints (word (firstTerm v)) (word (partialSum (scaledGram (realM X)) v k)) (rowBound X) k

def cost (X : Integral m n) (scale : ℕ) (p : ZV m) : ℝ :=
  correction (realM X) (proposalWidth scale) (gadgetWidth scale) (realV p)

variable {X : Integral m n} {scale : ℕ} {p : ZV m}

theorem cost_bounds (hr : rowBound X ≤ 2^35) (p : ZV m) (scale : ℕ) :
    let t := firstTerm (scaledImage (realM X) scale (realV p))
    t ≤ cost X scale p ∧ cost X scale p ≤ 2 * t := by
  dsimp only
  have h := scaledGram_contraction _ (rowBound_spec X)
    (Nat.cast_nonneg _) (by exact_mod_cast hr)
  let v := scaledImage (realM X) scale (realV p)
  have hy := (gap scale h).inverse_apply v
  rw [complement_eq, sub_mulVec, one_mulVec, ← complement_eq _ scale] at hy
  have ⟨hl, hu⟩ := h.series hy 0
  simp only [Nat.zero_add, pow_zero, one_mulVec, pow_one, Finset.sum_range_one,
    ← sq_dot] at hl hu
  have hp := mul_le_mul_of_nonneg_right h.half (sq_nonneg' v)
  rw [cost, correction_eq, firstTerm]
  constructor
  · exact div_le_div_of_nonneg_right (sub_nonneg.mp hl) (by positivity)
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hu, hp]

theorem first_le_cost (hr : rowBound X ≤ 2^35) (p : ZV m) (scale : ℕ) :
    firstTerm (scaledImage (realM X) scale (realV p)) ≤ cost X scale p :=
  (cost_bounds hr p scale).1

theorem interval_spec (hr : rowBound X ≤ 2^35) (hs : scale ≤ 30) (hn : n ≤ 2^16)
    (hd : firstTerm (scaledImage (realM X) scale (realV p)) ≤ 64)
    {k : ℕ} (hk : k ≤ 224) :
    let bd := interval X scale p k
    value bd.lo ≤ cost X scale p ∧ cost X scale p ≤ value bd.hi ∧
      value bd.hi ≤ 2 * cost X scale p + 1 ∧
      (k = 224 → value bd.hi ≤ cost X scale p + 1/2^214) := by
  let v := scaledImage (realM X) scale (realV p)
  let H := scaledGram (realM X)
  have h := scaledGram_contraction _ (rowBound_spec X) (Nat.cast_nonneg _)
    (by exact_mod_cast hr)
  have hn0 : 0 ≤ firstTerm v := div_nonneg (sq_nonneg' _) (by positivity)
  have h0 := partial_nonneg h hn hd (nonzero_firstTerm X p hs) hk
  have ht := refine_words scale (rowBound_spec X) hr hn (realV p) hd hk
    (word_cast h0) (word_cast hn0)
  have hc : 0 ≤ cost X scale p := hn0.trans (first_le_cost hr p scale)
  let u := word (partialSum H v k)
  let l := word (firstTerm v)
  change (u : ℝ) / 2^224 - 1/2^216 ≤ cost X scale p ∧
    cost X scale p ≤ (u : ℝ) / 2^224 + (tailWord l (rowBound X) k : ℝ) / 2^224 + 1/2^216 at ht
  change value (u - 256) ≤ cost X scale p ∧ cost X scale p ≤ value (u + tailWord l (rowBound X) k + 256) ∧
    value (u + tailWord l (rowBound X) k + 256) ≤ 2 * cost X scale p + 1 ∧
    (k = 224 → value (u + tailWord l (rowBound X) k + 256) ≤ cost X scale p + 1/2^214)
  unfold value
  push_cast
  refine ⟨?_, by linarith, ?_, ?_⟩
  · by_cases hu : 256 ≤ u
    · rw [Nat.cast_sub hu]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : u ≤ 256), Nat.cast_zero, zero_div]
      exact hc
  · have h1 : (tailWord l (rowBound X) k:ℝ) ≤ (l:ℝ) + 2 := by exact_mod_cast tail_le hr l k
    have h2 : (l:ℝ) / 2^224 ≤ cost X scale p := (value_word hn0).trans (first_le_cost hr p scale)
    linarith
  · intro he
    have hl : l ≤ 64 * 2^224 := by
      have he' : (l:ℝ) ≤ 64 * 2^224 := (div_le_iff₀ (by positivity)).mp ((value_word hn0).trans hd)
      exact_mod_cast he'
    have hw : (tailWord l (rowBound X) k : ℝ) ≤ 66 := by
      rw [he]
      exact_mod_cast last_tail hr hl
    linarith

/-- Both endpoints fit in eight limbs. The upward increment in the
Q32.32 prefix comparison also fits in one word. -/
theorem interval_fits (hr : rowBound X ≤ 2^35) (hs : scale ≤ 30) (hn : n ≤ 2^16)
    (hd : firstTerm (scaledImage (realM X) scale (realV p)) ≤ 64)
    {k : ℕ} (hk : k ≤ 224) :
    let bd := interval X scale p k
    bd.lo < 2^256 ∧ bd.hi < 2^256 ∧ bd.hi / 2^192 + 1 < 2^64 := by
  obtain ⟨hl, hu, ha, -⟩ := interval_spec hr hs hn hd hk
  have hc : cost X scale p ≤ 128 := by linarith [(cost_bounds hr p scale).2]
  have hh : value (interval X scale p k).hi ≤ 257 := by linarith
  have bound (a : ℕ) (h : value a ≤ 257) : a ≤ 257 * 2^224 := by
    have h' : (a:ℝ) ≤ 257 * 2^224 := (div_le_iff₀ (by positivity)).mp h
    exact_mod_cast h'
  have hlo := bound _ (hl.trans (hu.trans hh))
  have hhi := bound _ hh
  dsimp only
  omega

end Decision

end
end SigabaNeo.Lattices.GPU.Trapdoor

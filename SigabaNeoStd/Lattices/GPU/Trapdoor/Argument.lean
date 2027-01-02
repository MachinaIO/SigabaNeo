import SigabaNeoStd.Lattices.GPU.Trapdoor.Double
import SigabaNeoStd.Lattices.GPU.Trapdoor.Filter

/-!
# Exponent arithmetic in the two scalar CUDA paths

The white path converts a distance once. The gadget path splits a 192-bit
distance into three limbs, scales by an exact power of two and multiplies
by an outward-rounded reciprocal. The denominator stays factored throughout.
Error budgets in this file are multiples of 2⁻⁵².
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

noncomputable section

namespace Double

def bounds (lo hi : ℝ) : FilterData :=
  ⟨lo, hi, (expBounds lo hi).1, (expBounds lo hi).2⟩

structure Encloses (n x l u : ℝ) : Prop where
  nonneg : 0 ≤ l
  lower : RoundDown (n / 2^52) x l
  upper : RoundUp (n / 2^52) x u

namespace Encloses

variable {n m k x y l u a b : ℝ}

theorem positive (h : Encloses n x l u) : 0 ≤ x := h.nonneg.trans h.lower.2

theorem rounded {x : ℝ} (hx : 0 ≤ x) : Encloses 1 x (down x) (up x) :=
  ⟨(mul_nonneg hx (by norm_num)).trans (down_bounds hx).1, down_bounds hx, up_bounds hx⟩

theorem add (h : Encloses n x l u) (g : Encloses n y a b) :
    Encloses n (x+y) (l+a) (u+b) := by
  refine ⟨add_nonneg h.nonneg g.nonneg, ⟨?_, add_le_add h.lower.2 g.lower.2⟩,
    ⟨add_le_add h.upper.1 g.upper.1, ?_⟩⟩
  · rw [add_mul]
    exact add_le_add h.lower.1 g.lower.1
  · rw [add_mul]
    exact add_le_add h.upper.2 g.upper.2

theorem scale (h : Encloses n x l u) {t : ℝ} (ht : 0 ≤ t) :
    Encloses n (x*t) (l*t) (u*t) := by
  refine ⟨mul_nonneg h.nonneg ht, ⟨?_, mul_le_mul_of_nonneg_right h.lower.2 ht⟩,
    ⟨mul_le_mul_of_nonneg_right h.upper.1 ht, ?_⟩⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h.lower.1 ht
  · rw [mul_right_comm x]
    exact mul_le_mul_of_nonneg_right h.upper.2 ht

theorem divide (h : Encloses n x l u) {t : ℝ} (ht : 0 ≤ t) :
    Encloses n (x/t) (l/t) (u/t) := by
  simp only [div_eq_mul_inv]
  exact h.scale (inv_nonneg.mpr ht)

theorem round (h : Encloses n x l u)
    (hl : 1 - k / 2^52 ≤ (1 - n / 2^52) * (1 - 1 / 2^52))
    (hu : (1 + n / 2^52) * (1 + 1 / 2^52) ≤ 1 + k / 2^52) :
    Encloses k x (down l) (up u) := by
  have dl := rounded h.nonneg
  have du := rounded (h.positive.trans h.upper.1)
  refine ⟨dl.nonneg, ⟨?_, dl.lower.2.trans h.lower.2⟩, ⟨h.upper.1.trans du.upper.1, ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_left hl h.positive).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h.lower.1 (by norm_num)).trans dl.lower.1
  · refine du.upper.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hu h.positive))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.upper.2 (by norm_num)

theorem mul (h : Encloses n x l u) (g : Encloses m y a b)
    (hn : 0 ≤ 1 - n / 2^52)
    (hl : 1 - k / 2^52 ≤ (1 - n / 2^52) * (1 - m / 2^52) * (1 - 1 / 2^52))
    (hu : (1 + n / 2^52) * (1 + m / 2^52) * (1 + 1 / 2^52) ≤ 1 + k / 2^52) :
    Encloses k (x*y) (down (l*a)) (up (u*b)) := by
  have hx := h.positive
  have hy := g.positive
  have dl := rounded (mul_nonneg h.nonneg g.nonneg)
  have du := rounded (mul_nonneg (hx.trans h.upper.1) (hy.trans g.upper.1))
  refine ⟨dl.nonneg, ⟨?_, dl.lower.2.trans (mul_le_mul h.lower.2 g.lower.2 g.nonneg hx)⟩,
    ⟨(mul_le_mul h.upper.1 g.upper.1 hy (hx.trans h.upper.1)).trans du.upper.1, ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_left hl (mul_nonneg hx hy)).trans ?_
    rw [← mul_assoc, mul_mul_mul_comm x y]
    have hd := mul_le_mul g.lower.1 h.lower.1 (mul_nonneg hx hn) g.nonneg
    rw [mul_comm (y * _) _, mul_comm a l] at hd
    exact (mul_le_mul_of_nonneg_right hd (by norm_num)).trans dl.lower.1
  · refine du.upper.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hu (mul_nonneg hx hy)))
    rw [← mul_assoc, mul_mul_mul_comm x y]
    have h0 := (hy.trans g.upper.1)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h.upper.2 g.upper.2 h0 ((hx.trans h.upper.1).trans h.upper.2)) (by norm_num)

theorem reciprocal (h : Encloses 8 x l u) (hx : 0 < x) :
    Encloses 10 (1/x) (down (1/u)) (up (1/l)) := by
  have hl := (mul_pos hx (by norm_num : (0:ℝ) < 1-8/2^52)).trans_le h.lower.1
  have hu := hx.trans_le h.upper.1
  have dl := rounded (by positivity : 0 ≤ (1:ℝ)/u)
  have du := rounded (by positivity : 0 ≤ (1:ℝ)/l)
  refine ⟨dl.nonneg, ⟨?_, dl.lower.2.trans (one_div_le_one_div_of_le hx h.upper.1)⟩,
    ⟨(one_div_le_one_div_of_le hl h.lower.2).trans du.upper.1, ?_⟩⟩
  · apply le_trans _ dl.lower.1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hx hu]
    linarith only [h.upper.2, hx]
  · apply le_trans du.upper.2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hl hx]
    linarith only [h.lower.1, hx]

theorem narrow (h : Encloses 24 x l u) (hl : l < 64) : u - l ≤ 1 / 2^40 := by
  linarith only [hl, h.lower.1, h.upper.2]

end Encloses

def split (f : ℝ → ℝ) (d : ℕ) : ℝ :=
  f (f (d / 2^64 : ℕ) * 2^64 + f (d % 2^64 : ℕ))

theorem split_bounds (d : ℕ) : Encloses 3 d (split down d) (split up d) := by
  have e : ((d / 2^64 : ℕ) : ℝ) * 2^64 + ((d % 2^64 : ℕ) : ℝ) = d := by
    exact_mod_cast Nat.div_add_mod' d (2^64)
  have h := ((Encloses.rounded (Nat.cast_nonneg (α := ℝ) (d / 2^64))).scale
    (by norm_num : (0:ℝ) ≤ 2^64)).add (Encloses.rounded (Nat.cast_nonneg (d % 2^64)))
  rw [e] at h
  exact h.round (by norm_num) (by norm_num)

/-- The high word is combined with the already rounded low pair. -/
def triple (f : ℝ → ℝ) (d : ℕ) : ℝ :=
  f (f (d / 2^128 : ℕ) * 2^128 + split f (d % 2^128))

theorem triple_sum (d : ℕ) :
    Encloses 3 d (down (d / 2^128 : ℕ) * 2^128 + split down (d % 2^128))
      (up (d / 2^128 : ℕ) * 2^128 + split up (d % 2^128)) := by
  have e : ((d / 2^128 : ℕ) : ℝ) * 2^128 + ((d % 2^128 : ℕ) : ℝ) = d := by
    exact_mod_cast Nat.div_add_mod' d (2^128)
  have hd := Nat.cast_nonneg (α := ℝ) (d / 2^128)
  have t := Encloses.rounded hd
  have s : Encloses 3 (d / 2^128 : ℕ) (down (d / 2^128 : ℕ)) (up (d / 2^128 : ℕ)) :=
    ⟨t.nonneg,⟨by linarith only [hd,t.lower.1],t.lower.2⟩,
      ⟨t.upper.1,by linarith only [hd,t.upper.2]⟩⟩
  have h := (s.scale (by norm_num : (0:ℝ) ≤ 2^128)).add (split_bounds (d % 2^128))
  rwa [e] at h

theorem triple_bounds (d : ℕ) : Encloses 5 d (triple down d) (triple up d) :=
  (triple_sum d).round (by norm_num) (by norm_num)

end Double

/-- The four inputs of `resolve`. The white kernel uses the shorter conversion. -/
inductive Argument where
  | white (distance width : ℕ)
  | gadget (distance a b width : ℕ)

namespace Argument

open Double

def value : Argument → ℝ
  | .white d w => (d / (w:ℝ))^2
  | .gadget d a b w => (d / (w:ℝ))^2 * (1 / ((a:ℝ)*b))

def data : Argument → FilterData
  | .white d w => bounds (down ((down d / w) * (down d / w))) (up ((up d / w) * (up d / w)))
  | .gadget d a b w =>
    let l := Double.triple down d / w
    let u := Double.triple up d / w
    let rlo := down (1 / up (Double.split up a * Double.split up b))
    let rhi := up (1 / down (Double.split down a * Double.split down b))
    bounds (down (down (l*l) * rlo)) (up (up (u*u) * rhi))

def valid : Argument → Prop
  | .white _ _ => True
  | .gadget _ a b _ => 0 < a ∧ 0 < b

theorem enclosure (x : Argument) (h : x.valid) :
    Encloses 24 x.value x.data.lo x.data.hi := by
  cases x with
  | white d w =>
    have hd := (Encloses.rounded (Nat.cast_nonneg (α := ℝ) d)).divide (Nat.cast_nonneg w)
    rw [value, sq]
    exact hd.mul hd (by norm_num) (by norm_num) (by norm_num)
  | gadget d a b w =>
    have hd := (triple_bounds d).divide (Nat.cast_nonneg w)
    have hs := hd.mul hd (k := 12) (by norm_num) (by norm_num) (by norm_num)
    have hm := (split_bounds a).mul (split_bounds b) (k := 8) (by norm_num)
      (by norm_num) (by norm_num)
    obtain ⟨ha, hb⟩ := h
    rw [value, sq]
    exact hs.mul (hm.reciprocal (by positivity)) (by norm_num) (by norm_num) (by norm_num)

theorem steps (x : Argument) (h : x.valid) (hu : x.data.hi < 64) :
    FastExp x.data.lo x.data.hi x.data.l x.data.h ∧
      ∀ k : ℕ, 1 ≤ x.data.l * 2^k → ∃ m : ℕ, x.data.l * 2^k = m / 2^52 := by
  have he := x.enclosure h
  have hs := he.lower.2.trans he.upper.1
  have ht := expBounds_run he.nonneg hs hu.le
  have hg := expBounds_grid he.nonneg hs hu.le
  cases x <;> exact ⟨ht, hg⟩

end Argument

end
end SigabaNeo.Lattices.GPU.Trapdoor

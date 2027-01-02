import SigabaNeoStd.Lattices.GPU.Trapdoor.Endpoints
import SigabaNeoStd.Lattices.GPU.Trapdoor.Center

/-!
# Exponent range in the fast comparison

The argument is either zero or separated from zero by the integer denominator.
We use this for the directed products in the Horner steps. A lower bound
of 49/50 at the start of squaring leaves at least 2⁻⁵¹² even after all
fourteen squares, including the accumulated rounding losses.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

namespace Double

set_option exponentiation.threshold 540

/-- A conservative subset of the finite, nonnegative binary64 range.
The zero branch permits exact cancellation and a zero distance. -/
def InRange (x : ℝ) : Prop := x = 0 ∨ 1 / 2^512 ≤ x ∧ x ≤ 2^512

/-- This covers every rounded ratio, including the three-limb distance path. -/
def Separated (x : ℝ) : Prop := x = 0 ∨ 1 / 2^392 ≤ x

def Band (l u : ℝ) (s : ℝ × ℝ) : Prop :=
  (l ≤ s.1 ∧ s.1 ≤ u) ∧ (l ≤ s.2 ∧ s.2 ≤ u)

theorem factors {k : ℕ} (h : 1 ≤ k) (h' : k ≤ 5) :
    (1 / 2^16 ≤ bits (coeffDown k) ∧ bits (coeffDown k) ≤ 1/5000) ∧
    (1 / 2^16 ≤ bits (coeffUp k) ∧ bits (coeffUp k) ≤ 1/5000) := by
  interval_cases k <;> norm_num [bits, coeffDown, coeffUp]

private theorem factor_mul {x c : ℝ} (hx : Separated x) (hu : x ≤ 64)
    (hc : 1 / 2^16 ≤ c ∧ c ≤ 1/5000) :
    InRange (x*c) ∧ InRange (down (x*c)) ∧ InRange (up (x*c)) ∧
    0 ≤ down (x*c) ∧ down (x*c) ≤ up (x*c) ∧ up (x*c) ≤ 1/75 := by
  have h0 : 0 ≤ x := hx.elim (fun h ↦ by rw [h]) (le_trans (by norm_num))
  have c0 : 0 ≤ c := le_trans (by norm_num) hc.1
  have e := Encloses.rounded (mul_nonneg h0 c0)
  have u : up (x*c) ≤ 1/75 := by
    linarith only [e.upper.2, mul_le_mul hu hc.2 c0 (by norm_num)]
  refine ⟨?_, ?_, ?_, e.nonneg, e.lower.2.trans e.upper.1, u⟩
  all_goals
    rcases hx with rfl | h
    · left
      linarith only [e.lower.1, e.lower.2, e.upper.1, e.upper.2]
    · right
      constructor <;> linarith only [e.lower.1, e.lower.2, e.upper.1, u,
        mul_le_mul h hc.1 (by norm_num) h0]

/-- The two directed multiplications before the fused operations, including
their unrounded inputs. -/
theorem products_inRange {lo hi : ℝ} (hl : Separated lo) (hh : Separated hi)
    (hle : lo ≤ 64) (hu : hi ≤ 64) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ 5) :
    let a := lo * bits (coeffDown k)
    let b := hi * bits (coeffUp k)
    InRange a ∧ InRange b ∧ InRange (down a) ∧ InRange (up b) := by
  have l := factor_mul hl hle (factors h h').1
  have u := factor_mul hh hu (factors h h').2
  exact ⟨l.1, u.1, l.2.1, u.2.2.1⟩

theorem horner {lo hi : ℝ} (hl : Separated lo) (hh : Separated hi)
    (hle : lo ≤ 64) (hu : hi ≤ 64) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ 5)
    {s : ℝ × ℝ} (hs : Band 0 (11/10) s) :
    Band (63/64) (1 + 1 / 2^52) (step lo hi k s) := by
  obtain ⟨_, _, _, l0, l1, l2⟩ := factor_mul hl hle (factors h h').1
  obtain ⟨_, _, _, u0, u1, u2⟩ := factor_mul hh hu (factors h h').2
  have e {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/75) (hy : 0 ≤ y ∧ y ≤ 11/10) :
      63/64 ≤ down (1-x*y) ∧ down (1-x*y) ≤ up (1-x*y) ∧
      up (1-x*y) ≤ 1 + 1/2^52 := by
    have pu := mul_le_mul hx' hy.2 hy.1 (by norm_num)
    have pd := mul_nonneg hx hy.1
    have r := Encloses.rounded (show 0 ≤ 1 - x*y by linarith only [pu])
    exact ⟨by linarith only [pu, r.lower.1], r.lower.2.trans r.upper.1,
      by linarith only [pd, r.upper.2]⟩
  have a := e (u0.trans u1) u2 hs.2
  have b := e l0 (l1.trans l2) hs.1
  exact ⟨⟨a.1, a.2.1.trans a.2.2⟩, ⟨b.1.trans b.2.1, b.2.2⟩⟩

private theorem start {lo hi : ℝ} (hl : Separated lo) (hh : Separated hi)
    (hle : lo ≤ 64) (hu : hi ≤ 64) :
    Band (63/64) (1 + 1/2^52) (taylor lo hi) := by
  have keep {s : ℝ × ℝ} (h : Band (63/64) (1 + 1/2^52) s) : Band 0 (11/10) s := by
    unfold Band at *
    constructor <;> constructor <;> linarith
  have a := horner hl hh hle hu (k := 5) (by decide) (by decide)
    (s := (0, 1)) (by norm_num [Band])
  have b := horner hl hh hle hu (k := 4) (by decide) (by decide) (keep a)
  have c := horner hl hh hle hu (k := 3) (by decide) (by decide) (keep b)
  have d := horner hl hh hle hu (k := 2) (by decide) (by decide) (keep c)
  exact horner hl hh hle hu (k := 1) (by decide) (by decide) (keep d)

private theorem power_bounds {n : ℕ} (hn : n ≤ 14) :
    1 / 2^512 ≤ (49/50 : ℝ)^(2^n) ∧ (1 + 1/65536 : ℝ)^(2^n) ≤ 2 := by
  have he : 2^n ≤ 32 * 512 := Nat.pow_le_pow_right (by decide) hn
  constructor
  · apply le_trans _ (pow_le_pow_of_le_one (by norm_num) (by norm_num) he)
    rw [pow_mul, show (1:ℝ)/2^512 = (1/2 : ℝ)^512 by rw [div_pow, one_pow]]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · have h := one_add_pow_mul_le_one (x := 1/65536) (by norm_num) (by norm_num) (2^n)
    have hu : ((2^n : ℕ) : ℝ) ≤ 32 * 512 := by exact_mod_cast he
    have e := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1 - ((2^n : ℕ) : ℝ) * (1/65536)
      by linarith only [hu]) (show 0 ≤ (1 + 1/65536 : ℝ)^(2^n) by positivity)
    linarith only [e, h]

private def Track (n : ℕ) (x : ℝ) : Prop :=
  (49/50 : ℝ)^(2^n) ≤ x * (1 - 1/2^52) ∧
  x * (1 + 1/2^52) ≤ (1 + 1/65536 : ℝ)^(2^n)

private theorem track_step {n : ℕ} {x : ℝ} (t : Track n x) :
    Track (n+1) (down (x*x)) ∧ Track (n+1) (up (x*x)) := by
  have hx : 0 ≤ x := by
    linarith only [t.1, show (0:ℝ) ≤ (49/50)^(2^n) by positivity]
  have e := Encloses.rounded (mul_self_nonneg x)
  have l := pow_le_pow_left₀ (by positivity) t.1 2
  have u := pow_le_pow_left₀ (by positivity) t.2 2
  unfold Track
  rw [pow_succ, pow_mul, pow_mul]
  constructor <;> constructor <;>
    linarith only [l, u, e.lower.1, e.lower.2, e.upper.1, e.upper.2]

private theorem track {s : ℝ × ℝ} (hs : Band (63/64) (1 + 1/2^52) s) (n : ℕ) :
    Track n (square^[n] s).1 ∧ Track n (square^[n] s).2 := by
  induction n with
  | zero =>
    unfold Track
    simp only [pow_zero, pow_one, Function.iterate_zero_apply]
    constructor <;> constructor <;> linarith only [hs.1.1, hs.1.2, hs.2.1, hs.2.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(track_step ih.1).1, (track_step ih.2).2⟩

private theorem track_range {n : ℕ} (hn : n ≤ 14) {x : ℝ} (hx : Track n x) :
    1 / 2^512 ≤ x ∧ x ≤ 2 := by
  have t := power_bounds hn
  constructor <;> linarith only [t.1, t.2, hx.1, hx.2]

/-- This covers the Taylor result and each of the fourteen directed squarings. -/
theorem squares_inRange {lo hi : ℝ} (hl : Separated lo) (hh : Separated hi)
    (hle : lo ≤ 64) (hu : hi ≤ 64) {n : ℕ} (hn : n ≤ 14) :
    let s := square^[n] (taylor lo hi)
    (1/2^512 ≤ s.1 ∧ s.1 ≤ 2) ∧ (1/2^512 ≤ s.2 ∧ s.2 ≤ 2) := by
  have t := track (start hl hh hle hu) n
  exact ⟨track_range hn t.1, track_range hn t.2⟩

/-- Bounds on the two exact fused expressions and their rounded results. -/
theorem step_inRange {lo hi : ℝ} (hl : Separated lo) (hh : Separated hi)
    (hle : lo ≤ 64) (hu : hi ≤ 64) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ 5)
    {s : ℝ × ℝ} (hl' : 0 ≤ s.1 ∧ s.1 ≤ 11/10) (hu' : 0 ≤ s.2 ∧ s.2 ≤ 11/10) :
    (1/2^512 ≤ 1 - up (hi * bits (coeffUp k)) * s.2 ∧
        1 - up (hi * bits (coeffUp k)) * s.2 ≤ 2^512) ∧
      (1/2^512 ≤ 1 - down (lo * bits (coeffDown k)) * s.1 ∧
        1 - down (lo * bits (coeffDown k)) * s.1 ≤ 2^512) ∧
      InRange (step lo hi k s).1 ∧ InRange (step lo hi k s).2 := by
  have hL := factor_mul hl hle (factors h h').1
  have hH := factor_mul hh hu (factors h h').2
  have use {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/75) (hy : 0 ≤ y ∧ y ≤ 11/10) :
      1/2^512 ≤ 1-x*y ∧ 1-x*y ≤ 2^512 := by
    constructor <;> linarith only [mul_le_mul hx' hy.2 hy.1 (by norm_num), mul_nonneg hx hy.1]
  obtain ⟨_, _, _, l0, l1, l2⟩ := hL
  obtain ⟨_, _, _, h0, h1, h2⟩ := hH
  have r := horner hl hh hle hu h h' (s := s) ⟨hl', hu'⟩
  refine ⟨use (h0.trans h1) h2 hu', use l0 (l1.trans l2) hl', Or.inr ?_, Or.inr ?_⟩
  all_goals constructor <;> linarith only [r.1.1, r.1.2, r.2.1, r.2.2]

/-- The pre-rounding products in each of the squarings are also normal. -/
theorem square_inputs {lo hi : ℝ} (hl : Separated lo) (hh : Separated hi)
    (hle : lo ≤ 64) (hu : hi ≤ 64) {n : ℕ} (hn : n < 14) :
    let s := square^[n] (taylor lo hi)
    InRange (s.1 * s.1) ∧ InRange (s.2 * s.2) := by
  have t := track (start hl hh hle hu) n
  have r {x : ℝ} (ht : Track n x) : InRange (x*x) := by
    have l := (track_range (Nat.succ_le_iff.mpr hn) (track_step ht).1).1
    have u := (track_range (Nat.succ_le_iff.mpr hn) (track_step ht).2).2
    exact Or.inr ⟨l.trans (down_le _), (le_up _).trans (u.trans (by norm_num))⟩
  exact ⟨r t.1, r t.2⟩

/-- The two final products compared to the 26-bit prefix. -/
theorem compare_range {lo hi : ℝ} (hl : Separated lo) (hh : Separated hi)
    (hle : lo ≤ 64) (hu : hi ≤ 64) {b : ℕ} (hb : b < 16) :
    InRange ((expBounds lo hi).1 * 2^(26+b)) ∧
    InRange ((expBounds lo hi).2 * 2^(26+b)) := by
  have h := squares_inRange hl hh hle hu (n := 14) le_rfl
  have scale {x : ℝ} (hx : 1/2^512 ≤ x ∧ x ≤ 2) : InRange (x * 2^(26+b)) := by
    right
    have s : (1:ℝ) ≤ 2^(26+b) := one_le_pow₀ (by norm_num)
    have u : (2:ℝ)^(26+b) ≤ 2^41 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨hx.1.trans (le_mul_of_one_le_right (le_trans (by positivity) hx.1) s),
      (mul_le_mul hx.2 u (by positivity) (by norm_num)).trans (by norm_num)⟩
  exact ⟨scale h.1, scale h.2⟩

theorem source_separated {s c : ℝ} {h : ℕ} (f : Geometric.Source s c h) (z : ℤ) :
    Separated (f.data z).lo ∧ Separated (f.data z).hi := by
  have e := (f.arg z).enclosure (f.valid z)
  have l := e.lower.1
  have u := e.upper.1
  unfold Geometric.Source.data
  by_cases a : (f.arg z).numerator = 0
  · have eq : (f.arg z).value = 0 := by rw [Argument.value_eq, a]; simp
    exact ⟨Or.inl (by linarith only [e.nonneg, eq, e.lower.2]),
      Or.inl (by linarith only [eq, u, e.upper.2])⟩
  · have hd : (0:ℝ) < (f.arg z).denominator := by exact_mod_cast (f.denom z).1
    have hnum : (1:ℝ) ≤ (f.arg z).numerator := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr a
    have hden : ((f.arg z).denominator:ℝ) ≤ 2^326 := by exact_mod_cast (f.denom z).2
    have v : 1 / 2^326 ≤ (f.arg z).value := by
      rw [Argument.value_eq]
      exact div_le_div₀ (Nat.cast_nonneg _) hnum hd hden
    exact ⟨Or.inr (by linarith only [v, l]), Or.inr (by linarith only [v, u])⟩

theorem endpoints_separated (x : Decision.Bounds) :
    Separated (Decision.data x).lo ∧ Separated (Decision.data x).hi := by
  constructor
  · change Separated (down ((x.lo / 2^192 : ℕ) : ℝ) / 2^32)
    by_cases e : x.lo / 2^192 = 0
    · left
      rw [e]
      simp [down]
    right
    have p : (1:ℝ) ≤ (x.lo / 2^192 : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    linarith only [p, (down_bounds ((by norm_num : (0:ℝ) ≤ 1).trans p)).1]
  · right
    change 1/2^392 ≤ up ((x.hi / 2^192 + 1 : ℕ) : ℝ) / 2^32
    have h : (1:ℝ) ≤ (x.hi / 2^192 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
    linarith only [h, le_up ((x.hi / 2^192 + 1 : ℕ) : ℝ)]

/-- The two sampling paths through the comparison in gaussian.cuh. -/
theorem source_range {s c : ℝ} {h : ℕ} (f : Geometric.Source s c h) (z : ℤ)
    (hu : (f.data z).hi < 64) {b : ℕ} (hb : b < 16) :
    InRange ((f.data z).l * 2^(26+b)) ∧ InRange ((f.data z).h * 2^(26+b)) := by
  have e := (f.arg z).enclosure (f.valid z)
  have a := source_separated f z
  have r := compare_range a.1 a.2 (e.lower.2.trans (e.upper.1.trans hu.le)) hu.le hb
  unfold Geometric.Source.data at r ⊢
  generalize f.arg z = v at r ⊢
  cases v <;> exact r

/-- The same comparison on the two integer prefixes in perturb.cuh. -/
theorem endpoints_range (x : Decision.Bounds) (h : Decision.value x.lo ≤ Decision.value x.hi)
    (hu : (Decision.data x).hi < 64) :
    InRange ((Decision.data x).l * 2^26) ∧ InRange ((Decision.data x).h * 2^26) := by
  have a := endpoints_separated x
  exact compare_range a.1 a.2 ((Decision.lo_le x.lo).trans (h.trans ((Decision.le_hi x.hi).trans hu.le)))
    hu.le (b := 0) (by decide)

/-- Nonzero values in this range use strictly interior exponents in binary64. -/
theorem InRange.exponent {x : ℝ} (h : InRange x) (hx : x ≠ 0) :
    -1022 < Int.log 2 x ∧ Int.log 2 x < 1023 := by
  obtain ⟨hl, hu⟩ := h.resolve_left hx
  have low : (2:ℝ)^(-512:ℤ) ≤ x := by
    rw [zpow_neg, ← one_div]
    exact hl
  have high : x ≤ (2:ℝ)^(512:ℤ) := by exact hu
  have h1 := Int.log_mono_right (b := 2) (by positivity) low
  have h2 := Int.log_mono_right (b := 2) ((by positivity : (0:ℝ) < 1/2^512).trans_le hl) high
  have e (z : ℤ) : Int.log 2 ((2:ℝ)^z) = z := by
    simpa only [Nat.cast_ofNat] using Int.log_zpow (R := ℝ) (by decide : 1 < 2) z
  rw [e] at h1 h2
  omega

/-- A conversion, multiplication or reciprocal that encloses a ratio of
the bounded integers in the scalar path. The split conversion and the two
denominator products also use this bound. -/
theorem Encloses.inRange {n l u : ℝ} {a b : ℕ}
    (e : Encloses n ((a:ℝ) / b) l u)
    (hn : n ≤ 24) (ha : a ≤ 2^384) (hb : 0 < b) (hu : b ≤ 2^326) :
    InRange l ∧ InRange u := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have ht : (a:ℝ) / b ≤ 2^384 := by
    apply le_trans (div_le_self (Nat.cast_nonneg _) hb')
    exact_mod_cast ha
  have hv := mul_le_mul_of_nonneg_left hn e.positive
  by_cases hz : a = 0
  · have h0 : (a:ℝ) / b = 0 := by simp [hz]
    exact ⟨Or.inl (by linarith only [e.nonneg, h0, e.lower.2]),
      Or.inl (by linarith only [h0, hv, e.upper.1, e.upper.2])⟩
  have va : (1:ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have vb : (b:ℝ) ≤ 2^326 := by exact_mod_cast hu
  have t := div_le_div₀ (Nat.cast_nonneg _) va hp vb
  constructor <;> right <;> constructor <;>
    linarith only [t, ht, hv, e.lower.1, e.lower.2, e.upper.1, e.upper.2]

theorem argument_range (x : Argument) (hv : x.valid)
    (hz : x.numerator < 2^384) (hd : 0 < x.denominator ∧ x.denominator ≤ 2^326) :
    InRange x.data.lo ∧ InRange x.data.hi := by
  have e := x.enclosure hv
  rw [Argument.value_eq] at e
  exact e.inRange le_rfl hz.le hd.1 hd.2

/-- The three-limb distance conversions, the normalized distance and its square. -/
theorem distance_range {d w : ℕ} (hd : d*d < 2^384) (hw : 0 < w) (hu : w*w ≤ 2^326) :
    let l := Double.triple down d / w
    let h := Double.triple up d / w
    (InRange (Double.triple down d) ∧ InRange (Double.triple up d)) ∧
    (InRange l ∧ InRange h) ∧ (InRange (down (l*l)) ∧ InRange (up (h*h))) := by
  have h1 : d ≤ 2^384 := (show d ≤ d*d by nlinarith).trans hd.le
  have e := triple_bounds d
  have a := e.divide (Nat.cast_nonneg w)
  have b := a.mul a (k := 12) (by norm_num) (by norm_num) (by norm_num)
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul] at b
  exact ⟨(show Encloses 5 ((d:ℝ) / (1:ℕ)) _ _ from by simpa using e).inRange
    (by norm_num) h1 (by decide) (by decide),
    a.inRange (by norm_num) h1 hw ((Nat.le_mul_of_pos_right w hw).trans hu),
    b.inRange (by norm_num) hd.le (by positivity) hu⟩

/-- Product and reciprocal used for the two gadget denominators. -/
theorem denominator_range {a b : ℕ} (h : 0 < a*b) (hu : a*b ≤ 2^326) :
    let l := down (Double.split down a * Double.split down b)
    let u := up (Double.split up a * Double.split up b)
    (InRange l ∧ InRange u) ∧ (InRange (down (1/u)) ∧ InRange (up (1/l))) := by
  have m := (split_bounds a).mul (split_bounds b) (k := 8) (by norm_num)
    (by norm_num) (by norm_num)
  rw [← Nat.cast_mul] at m
  have e := m.reciprocal (by exact_mod_cast h)
  have v : a*b ≤ 2^384 := hu.trans (by decide)
  have t := m
  rw [← div_one ((a*b:ℕ) : ℝ), ← Nat.cast_one (R := ℝ)] at t
  rw [← Nat.cast_one (R := ℝ)] at e
  exact ⟨t.inRange (by norm_num) v (by decide) (by decide),
    by simpa only [Nat.cast_one] using e.inRange (by norm_num) (by decide) h hu⟩

/-- Rounding the signed center and its divisor, then rounding the quotient,
keeps every nonzero hint in range. -/
theorem center_range {c : ℤ} {d : ℕ} {q : ℝ} (hc : |c| < 2^127) (hd : 0 < d)
    (hu : d < 2^64) (h : Geometric.Hint c d q) : InRange |q| := by
  obtain ⟨a, e, ha, he, hq⟩ := h
  have h1 : (0:ℝ) < d := by exact_mod_cast hd
  have h2 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have r := Geometric.hint_error h1 ha he hq
  have t := abs_le.mp ((abs_abs_sub_abs_le_abs_sub q ((c:ℝ)/d)).trans r)
  rw [abs_div, abs_of_pos h1] at t
  by_cases h0 : c = 0
  · left
    simp only [h0, Int.cast_zero, abs_zero, zero_div] at t
    linarith [abs_nonneg q]
  right
  have n : (1:ℝ) ≤ |(c:ℝ)| := by exact_mod_cast Int.one_le_abs h0
  have lo : (1:ℝ) / 2^64 ≤ |(c:ℝ)| / d :=
    div_le_div₀ (abs_nonneg _) n h1 (by exact_mod_cast hu.le)
  have hi : |(c:ℝ)| / d ≤ 2^127 :=
    (div_le_self (abs_nonneg _) h2).trans (by exact_mod_cast hc.le)
  constructor <;> linarith only [t.1, t.2, lo, hi]

end Double

end
end SigabaNeo.Lattices.GPU.Trapdoor

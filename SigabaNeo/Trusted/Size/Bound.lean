import SigabaNeo.Trusted.Size
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Prod.Lex.Basic

/-!
# Bounds on resources

Only the bound interpretation of `Size` carries a linear order on logarithmic
leading terms. Exact integer expressions use their own comparison, which
also distinguishes coefficients and lower terms.
-/

namespace SigabaNeo

open Filter Topology

namespace Size

def c : Size .bound → ℚ
  | .exponential c _ _ _ _ => c

def d : Size .bound → ℚ
  | .exponential _ d _ _ _ => d

def e : Size .bound → ℚ
  | .exponential _ _ e _ _ => e

@[simp] theorem c_exponential (c d e : ℚ) (hc hg) :
    (exponential c d e hc hg).c = c := rfl

@[simp] theorem d_exponential (c d e : ℚ) (hc hg) :
    (exponential c d e hc hg).d = d := rfl

@[simp] theorem e_exponential (c d e : ℚ) (hc hg) :
    (exponential c d e hc hg).e = e := rfl

theorem c_pos (t : Size .bound) : 0 < t.c := by
  cases t with | exponential _ _ _ hc _ => exact hc

theorem growing (t : Size .bound) : 0 < t.d ∨ t.d = 0 ∧ 0 < t.e := by
  cases t with | exponential _ _ _ _ h => exact h

@[ext] theorem ext {a b : Size .bound} (hc : a.c = b.c) (hd : a.d = b.d)
    (he : a.e = b.e) : a = b := by
  cases a
  cases b
  simp only [c, d, e] at hc hd he
  subst_vars
  rfl

private def boundKey (t : Size .bound) : ℚ ×ₗ (ℚ ×ₗ ℚ) := toLex (t.d, toLex (t.e, t.c))

instance : LinearOrder (Size .bound) := LinearOrder.lift' boundKey (by
  intro t u h
  change toLex (t.d, toLex (t.e, t.c)) = toLex (u.d, toLex (u.e, u.c)) at h
  have hd := congrArg (fun x => (ofLex x).1) h
  have he := congrArg (fun x => (ofLex (ofLex x).2).1) h
  have hc := congrArg (fun x => (ofLex (ofLex x).2).2) h
  exact Size.ext hc hd he)

/-- Polynomial degree, with multiplicative subpolynomial factors absorbed. -/
def polynomial (a : ℚ) (ha : 0 < a) : Size .bound :=
  .exponential a 0 1 ha (Or.inr ⟨rfl, by decide⟩)

/-- One bit of log strength per unit of the family index. -/
def linearExponent : Size .bound := .exponential 1 1 0 (by decide) (Or.inl (by decide))

noncomputable def scale (t : Size .bound) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (t.d : ℝ) * (Real.logb 2 n) ^ (t.e : ℝ)

/-- Signed slack on the leading coefficient. -/
noncomputable def bound (t : Size .bound) (slack : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (((t.c : ℝ) + slack) * t.scale n)

private theorem eventually_large : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1

theorem scale_pos (t : Size .bound) : ∀ᶠ n in atTop, 0 < t.scale n := by
  filter_upwards [eventually_large] with n hn
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (Real.logb_pos (by norm_num) hn) _)

private theorem scale_ratio {t u : Size .bound}
    (h : t.d < u.d ∨ t.d = u.d ∧ t.e < u.e) :
    Tendsto (fun n => t.scale n / u.scale n) atTop (𝓝 0) := by
  rcases h with hd | ⟨hd, he⟩
  · have hp : 0 < (u.d : ℝ) - t.d := sub_pos.mpr (by exact_mod_cast hd)
    let r : ℝ := t.e - u.e
    have hlim := ((isLittleO_log_rpow_rpow_atTop r hp).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (Real.log 2 ^ r)
    rw [zero_div] at hlim
    apply hlim.congr'
    filter_upwards [eventually_large] with n hn
    have hpos : 0 < (n : ℝ) := by linarith
    have hl := Real.log_pos hn
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [Function.comp_def, scale, Real.logb, r]
    rw [Real.rpow_sub hpos, Real.rpow_sub hl, Real.rpow_sub hl2,
      Real.div_rpow hl.le hl2.le, Real.div_rpow hl.le hl2.le]
    field_simp
  · have hp : 0 < (u.e : ℝ) - t.e := sub_pos.mpr (by exact_mod_cast he)
    have hlim := (tendsto_rpow_neg_atTop hp).comp
      ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
    apply hlim.congr'
    filter_upwards [eventually_large] with n hn
    have hpos : 0 < (n : ℝ) := by linarith
    have hl := Real.logb_pos (by norm_num : (1:ℝ) < 2) hn
    simp only [Function.comp_apply, neg_sub, Real.rpow_sub hl, scale, hd]
    field_simp

/-- Strict lexicographic order leaves room between the two slackened bounds. -/
theorem separates {t u : Size .bound} (h : t < u) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ η ≤ ε ∧
      ∀ᶠ n in atTop, t.bound δ n < u.bound (-η) n := by
  change boundKey t < boundKey u at h
  simp only [boundKey, Prod.Lex.lt_iff, ofLex_toLex] at h
  have huc : 0 < (u.c : ℝ) := by exact_mod_cast u.c_pos
  by_cases hs : t.d < u.d ∨ t.d = u.d ∧ t.e < u.e
  · let η := min ε ((u.c : ℝ) / 2)
    have hη : 0 < η := lt_min hε (by positivity)
    have hu : 0 < (u.c : ℝ) - η := by grind [min_le_right ε ((u.c : ℝ) / 2)]
    have ht : 0 < (t.c : ℝ) + 1 := by exact_mod_cast (by linarith [t.c_pos] : 0 < t.c + 1)
    refine ⟨1, η, one_pos, hη, min_le_left .., ?_⟩
    filter_upwards [(scale_ratio hs).eventually_lt_const (div_pos hu ht), u.scale_pos] with n hn hn'
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have hz := (div_lt_div_iff₀ hn' ht).mp hn
    simpa only [mul_comm, sub_eq_add_neg] using hz
  · obtain ⟨hd, he, hc⟩ : t.d = u.d ∧ t.e = u.e ∧ t.c < u.c := by grind
    have hc' : (t.c : ℝ) < u.c := by exact_mod_cast hc
    let δ := ((u.c : ℝ) - t.c) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    refine ⟨δ, min ε δ, hδ, lt_min hε hδ, min_le_left .., ?_⟩
    filter_upwards [u.scale_pos] with n hn
    have heq : t.scale n = u.scale n := by simp [scale, hd, he]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    rw [heq]
    apply mul_lt_mul_of_pos_right _ hn
    dsimp [δ]
    linarith [min_le_right ε (((u.c : ℝ) - t.c) / 3)]

end Size

def CostLe (cost : ℕ → ℕ) (t : Size .bound) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (cost n : ℝ) ≤ t.bound ε n

/-- The intrinsic size of an assumption used at a scheme parameter. -/
structure Subst where
  α : ℚ
  k : ℚ
  m : ℚ
  α_pos : 0 < α
  k_pos : 0 < k

noncomputable def Subst.raw (s : Subst) (n : ℕ) : ℝ :=
  (s.α : ℝ) * (n : ℝ) ^ (s.k : ℝ) * (Real.logb 2 n) ^ (s.m : ℝ)

noncomputable def Subst.eval (s : Subst) (n : ℕ) : ℕ := ⌈s.raw n⌉₊

/-- Use the scheme's own index as the intrinsic index of an assumption. -/
def Subst.identity : Subst := ⟨1, 1, 0, by decide, by decide⟩

@[simp] theorem Subst.eval_identity (n : ℕ) : Subst.identity.eval n = n := by
  simp [Subst.eval, Subst.raw, Subst.identity]

noncomputable def Size.substCoeff (t : Size .bound) (s : Subst) : ℝ :=
  (t.c : ℝ) * (s.α : ℝ) ^ (t.d : ℝ) * (s.k : ℝ) ^ (t.e : ℝ)

/-- Clear the denominators of both rational exponents before comparing coefficients. -/
def Size.coeffLe (t : Size .bound) (s : Subst) (r : ℚ) : Prop :=
  let D := t.d.den * t.e.den
  r ^ D ≤ t.c ^ D * s.α ^ (t.d.num * (t.e.den : ℤ)) * s.k ^ (t.e.num * (t.d.den : ℤ))

instance (t : Size .bound) (s : Subst) (r : ℚ) : Decidable (t.coeffLe s r) := by
  unfold Size.coeffLe
  infer_instance

theorem Size.coeffLe_iff (t : Size .bound) (s : Subst) (r : ℚ) (hr : 0 < r) :
    t.coeffLe s r ↔ (r : ℝ) ≤ t.substCoeff s := by
  let D := t.d.den * t.e.den
  have hD : 0 < D := Nat.mul_pos t.d.den_pos t.e.den_pos
  have hd : (t.d : ℝ) * (D : ℝ) = ((t.d.num * (t.e.den : ℤ) : ℤ) : ℝ) := by
    simp [D, Rat.cast_def]; field_simp
  have he : (t.e : ℝ) * (D : ℝ) = ((t.e.num * (t.d.den : ℤ) : ℤ) : ℝ) := by
    simp [D, Rat.cast_def]; field_simp
  have ha : 0 < (s.α : ℝ) := by exact_mod_cast s.α_pos
  have hk : 0 < (s.k : ℝ) := by exact_mod_cast s.k_pos
  have hc : 0 < (t.c : ℝ) := by exact_mod_cast t.c_pos
  rw [← Real.rpow_le_rpow_iff (by positivity) (by unfold substCoeff; positivity)
    (show 0 < (D : ℝ) by exact_mod_cast hD)]
  unfold substCoeff
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc.le (by positivity),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul hk.le, hd, he, Real.rpow_intCast, Real.rpow_intCast,
    Real.rpow_natCast, Real.rpow_natCast]
  unfold coeffLe
  norm_cast

/-- A certified rational lower rounding of the composed coefficient. -/
def Size.substBound (t : Size .bound) (s : Subst) (r : ℚ) (hr : 0 < r)
    (_ : (r : ℝ) ≤ t.substCoeff s) : Size .bound :=
  .exponential r (s.k * t.d) (s.m * t.d + t.e) hr (by
    rcases t.growing with hd | ⟨hd, he⟩
    · exact Or.inl (mul_pos s.k_pos hd)
    · simp [hd, he])

/-- Decide the exact comparison with a rational target without approximating a real root. -/
def Size.covers (t : Size .bound) (s : Subst) (u : Size .bound) : Prop :=
  let d := s.k * t.d
  let e := s.m * t.d + t.e
  u.d < d ∨ u.d = d ∧ (u.e < e ∨ u.e = e ∧ t.coeffLe s u.c)

instance (t : Size .bound) (s : Subst) (u : Size .bound) : Decidable (t.covers s u) := by
  unfold Size.covers
  infer_instance

theorem Size.covers_iff (t : Size .bound) (s : Subst) (u : Size .bound) :
    t.covers s u ↔ ∃ (r : ℚ) (hr : 0 < r) (hc : (r : ℝ) ≤ t.substCoeff s),
      u ≤ t.substBound s r hr hc := by
  have le_iff (r hr hc) : u ≤ t.substBound s r hr hc ↔
      u.d < s.k * t.d ∨ u.d = s.k * t.d ∧
      (u.e < s.m * t.d + t.e ∨ u.e = s.m * t.d + t.e ∧ u.c ≤ r) := by
    change boundKey u ≤ boundKey _ ↔ _
    simp [boundKey, Prod.Lex.le_iff, substBound]
  unfold covers
  dsimp only
  constructor
  · intro h
    by_cases hcoef : t.coeffLe s u.c
    · exact ⟨u.c, u.c_pos, (t.coeffLe_iff s _ u.c_pos).mp hcoef, (le_iff ..).mpr (by grind)⟩
    · have ha : 0 < (s.α : ℝ) := by exact_mod_cast s.α_pos
      have hk : 0 < (s.k : ℝ) := by exact_mod_cast s.k_pos
      have hc : 0 < (t.c : ℝ) := by exact_mod_cast t.c_pos
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show 0 < t.substCoeff s by unfold substCoeff; positivity)
      exact ⟨r, by exact_mod_cast hr, hr'.le, (le_iff ..).mpr (by grind)⟩
  · rintro ⟨r, hr, hc, h⟩
    have h' := (le_iff ..).mp h
    have hcoef (hu : u.c ≤ r) : t.coeffLe s u.c :=
      (t.coeffLe_iff s _ u.c_pos).mpr ((by exact_mod_cast hu : (u.c : ℝ) ≤ r).trans hc)
    grind

namespace Subst

private theorem logn_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem logb_top : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private theorem raw_pos (s : Subst) : ∀ᶠ n in atTop, 0 < s.raw n := by
  filter_upwards [Size.eventually_large] with n hn
  have ha : 0 < (s.α : ℝ) := by exact_mod_cast s.α_pos
  have hl := Real.logb_pos (by norm_num : (1:ℝ) < 2) hn
  unfold raw
  positivity

private theorem log_raw (s : Subst) :
    Tendsto (fun n : ℕ => Real.log (s.raw n) / Real.log n) atTop (𝓝 (s.k : ℝ)) := by
  have h₁ := (tendsto_const_nhds (x := Real.log s.α)).div_atTop logn_top
  have h₂ := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logb_top).div_const
    (Real.log 2)).const_mul (s.m : ℝ)
  have h := (h₁.add (tendsto_const_nhds (x := (s.k : ℝ)))).add h₂
  simp only [zero_add, zero_div, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [Size.eventually_large] with n hn
  have ha : 0 < (s.α : ℝ) := by exact_mod_cast s.α_pos
  have hn' : 0 < (n : ℝ) := by linarith
  have hl := Real.logb_pos (by norm_num : (1:ℝ) < 2) hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln := Real.log_pos hn
  dsimp [Function.comp_def, raw]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul ha.ne' (by positivity),
    Real.log_rpow hn', Real.log_rpow hl]
  simp only [Real.logb]
  field_simp

theorem raw_top (s : Subst) : Tendsto s.raw atTop atTop := by
  have hk : 0 < (s.k : ℝ) := by exact_mod_cast s.k_pos
  have h := (s.log_raw.pos_mul_atTop hk logn_top)
  have hlog : Tendsto (fun n => Real.log (s.raw n)) atTop atTop := by
    apply h.congr'
    filter_upwards [Size.eventually_large] with n hn
    simp [div_mul_cancel₀ _ (Real.log_pos hn).ne']
  apply (Real.tendsto_exp_atTop.comp hlog).congr'
  filter_upwards [s.raw_pos] with n hn
  exact Real.exp_log hn

theorem eval_top (s : Subst) : Tendsto s.eval atTop atTop :=
  tendsto_nat_ceil_atTop.comp s.raw_top

private theorem eval_ratio (s : Subst) :
    Tendsto (fun n => (s.eval n : ℝ) / s.raw n) atTop (𝓝 1) :=
  tendsto_nat_ceil_div_atTop.comp s.raw_top

private theorem log_eval (s : Subst) :
    Tendsto (fun n => Real.logb 2 (s.eval n) / Real.logb 2 n) atTop (𝓝 (s.k : ℝ)) := by
  have h := (((s.eval_ratio.log one_ne_zero).div_atTop logn_top).add s.log_raw)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [s.raw_pos, s.eval_top.eventually_gt_atTop 0] with n hr he
  have he' : 0 < (s.eval n : ℝ) := by exact_mod_cast he
  simp only [Real.log_div he'.ne' hr.ne', Real.logb]
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  ring

/-- Limit of the quotient of the intrinsic and composed scales, including ceiling effects. -/
theorem scale_ratio (s : Subst) (t : Size .bound) (r : ℚ) (hr : 0 < r)
    (hc : (r : ℝ) ≤ t.substCoeff s) :
    Tendsto (fun n => t.scale (s.eval n) / (t.substBound s r hr hc).scale n) atTop
      (𝓝 ((s.α : ℝ) ^ (t.d : ℝ) * (s.k : ℝ) ^ (t.e : ℝ))) := by
  have ha : 0 < (s.α : ℝ) := by exact_mod_cast s.α_pos
  have hk : 0 < (s.k : ℝ) := by exact_mod_cast s.k_pos
  have h₁ := (s.eval_ratio.const_mul (s.α : ℝ))
  rw [mul_one] at h₁
  have h := (h₁.rpow_const (p := (t.d : ℝ)) (.inl ha.ne')).mul
    (s.log_eval.rpow_const (p := (t.e : ℝ)) (.inl hk.ne'))
  apply h.congr'
  filter_upwards [Size.eventually_large, s.eval_top.eventually_gt_atTop 0] with n hn he
  have hn' : 0 < (n : ℝ) := by linarith
  have hl := Real.logb_pos (by norm_num : (1:ℝ) < 2) hn
  have he' : 0 < (s.eval n : ℝ) := by exact_mod_cast he
  have hle : 0 ≤ Real.logb 2 (s.eval n) := Real.logb_nonneg (by norm_num) (by exact_mod_cast he)
  simp only [Size.scale, Size.substBound, Size.d_exponential, Size.e_exponential, raw, Rat.cast_mul, Rat.cast_add]
  rw [show (s.α : ℝ) * (s.eval n / ((s.α : ℝ) * (n : ℝ) ^ (s.k : ℝ) *
    Real.logb 2 n ^ (s.m : ℝ))) = s.eval n / ((n : ℝ) ^ (s.k : ℝ) *
    Real.logb 2 n ^ (s.m : ℝ)) by field_simp]
  rw [Real.div_rpow he'.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow hle hl.le, Real.rpow_add hl, ← Real.rpow_mul hn'.le, ← Real.rpow_mul hl.le]
  ring

end Subst

theorem Size.scale_top (t : Size .bound) : Tendsto t.scale atTop atTop := by
  rcases t.growing with hd | ⟨hd, he⟩
  · let s : Subst := ⟨1, t.d, t.e, by decide, hd⟩
    apply s.raw_top.congr
    intro n
    simp [Subst.raw, s, Size.scale]
  · have he' : 0 < (t.e : ℝ) := by exact_mod_cast he
    change Tendsto (fun n : ℕ => t.scale n) atTop atTop
    simpa [Size.scale, hd, Function.comp_def] using
      (tendsto_rpow_atTop he').comp Subst.logb_top

theorem Size.bound_top (t : Size .bound) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (t.bound ε) atTop atTop := by
  have hc : 0 < (t.c : ℝ) := by exact_mod_cast t.c_pos
  exact (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num : (1:ℝ) < 2)).comp
    (t.scale_top.const_mul_atTop (add_pos hc hε))

/-- A strict growth margin absorbs the upper-bound slack in a cost certificate. -/
theorem CostLe.eventually_bound_of_lt {f : ℕ → ℕ} {t u : Size .bound} (h : CostLe f t)
    (hlt : t < u) : ∀ᶠ n in atTop, (f n : ℝ) ≤ u.bound 0 n := by
  obtain ⟨δ, η, hδ, hη, _, hs⟩ := Size.separates hlt zero_lt_one
  filter_upwards [h δ hδ, hs, u.scale_pos] with n hn hs hp
  apply (hn.trans hs.le).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith : (u.c : ℝ) + -η ≤ u.c + 0) hp.le

/-- A finite sum of resources with the same upper growth still has that upper growth. -/
theorem CostLe.add {f g : ℕ → ℕ} {t : Size .bound} (hf : CostLe f t) (hg : CostLe g t) :
    CostLe (fun n => f n + g n) t := by
  intro ε hε
  have hh : 0 < ε / 2 := half_pos hε
  filter_upwards [hf _ hh, hg _ hh, t.scale_top.eventually_ge_atTop (1 / (ε/2))]
    with n hfn hgn hs
  have hs' : 1 ≤ ε / 2 * t.scale n := by
    simpa [mul_comm] using (div_le_iff₀ hh).mp hs
  have h2 : (2 : ℝ) ≤ 2 ^ (ε / 2 * t.scale n) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs'
  push_cast
  calc
    _ ≤ t.bound (ε/2) n + t.bound (ε/2) n := add_le_add hfn hgn
    _ = 2 * t.bound (ε/2) n := (two_mul _).symm
    _ ≤ 2 ^ (ε / 2 * t.scale n) * t.bound (ε/2) n :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by norm_num) _)
    _ = t.bound ε n := by unfold Size.bound; rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring

theorem CostLe.const (N : ℕ) (t : Size .bound) : CostLe (fun _ => N) t :=
  fun _ hε => (t.bound_top hε).eventually_ge_atTop N

/-- A concrete polynomial upper estimate with any fixed leading factor supplies a cost claim. -/
theorem CostLe.of_polynomial {f : ℕ → ℕ} (a : ℚ) (ha : 0 < a) (C : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ C * (n : ℝ) ^ (a : ℝ)) :
    CostLe f (.polynomial a ha) := by
  intro ε hε
  have hg := ((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop C
  filter_upwards [h, hg, Size.eventually_large] with n hn hC hn'
  have hp : 0 < (n : ℝ) := by linarith
  apply hn.trans
  calc
    _ ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (a : ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (n : ℝ) ^ ((a : ℝ) + ε) := by rw [Real.rpow_add hp, mul_comm]
    _ = _ := by
      simp only [Size.bound, Size.polynomial, Size.scale, Size.c_exponential, Size.d_exponential,
        Size.e_exponential, Rat.cast_zero, Rat.cast_one,
        Real.rpow_zero, Real.rpow_one, one_mul]
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp]

end SigabaNeo

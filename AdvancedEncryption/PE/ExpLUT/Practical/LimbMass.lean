import PE.ExpLUT.Practical.CenterError

/-! Gaussian mass of a radix coset in one RNS tower and one coefficient.
Sum the integer lifts and then the high digits, leaving the low digit
determined by the running residual. No finite cutoff is used here. -/
namespace AdvancedEncryption.ExpLUT.Practical.LimbMass
open PreimageSampling GPV SigabaNeo.Lattices CenterError FinitePE
open ZLattice
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000
variable {p : Params}

def rho (s x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-Real.pi * x^2 / s^2))

def lower := ENNReal.ofReal (1-1/2^160)
def upper := ENNReal.ofReal (1+1/2^160)

def Interval (n : ℕ) (ideal actual : ℝ≥0∞) : Prop :=
  lower^n * ideal ≤ actual ∧ actual ≤ upper^n * ideal

private theorem scalar_mass {s : ℝ} (hs : 8 ≤ s) (a : ℝ) :
    Interval 1 (ENNReal.ofReal s) (∑' z : ℤ, rho s (z-a)) := by
  have hp : 0 < s := by linarith
  let m := gaussianMass (perp B0) s (pt a)
  have hm : 0 < m := gaussianMass_pos _ _ hp _
  have e (z : ℤ) : rho s (z-a) = scalar hp a z * ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_toReal ((scalar hp a).apply_ne_top z), scalar_apply,
      ← ENNReal.ofReal_mul (by positivity)]
    unfold m at *
    rw [div_mul_cancel₀ _ hm.ne']
    rfl
  simp_rw [e]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h := Smoothing.shifted hs (pt a)
  rw [Smoothing.unit_covolume, div_one, Set.mem_Icc] at h
  rw [Interval, lower, upper, pow_one, pow_one, mul_comm _ (ENNReal.ofReal s),
    mul_comm (ENNReal.ofReal (1+1/2^160)), ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hp.le]
  exact ⟨ENNReal.ofReal_le_ofReal h.1, ENNReal.ofReal_le_ofReal h.2⟩

private theorem step {s a : ℝ} {j : ℕ} {c : ℝ≥0∞} {F : ℤ → ℝ≥0∞}
    (hs : 8 ≤ s) (h : ∀ z : ℤ, Interval j (c * rho s (z-a)) (F z)) :
    Interval (j+1) (c * ENNReal.ofReal s) (∑' z, F z) := by
  have t := scalar_mass hs a
  constructor
  · refine le_trans ?_ (tsum_le_tsum (fun z => (h z).1))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, pow_succ]
    convert mul_le_mul_right t.1 (lower^j * c) using 1 <;> ring
  · refine (tsum_le_tsum (fun z => (h z).2)).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, pow_succ]
    convert mul_le_mul_right t.2 (upper^j * c) using 1 <;> ring

private def root (p : Params) (j : ℕ) := Real.sqrt (normSq p j)
private theorem root_pos (p : Params) (j : ℕ) : 0 < root p j := by
  have h : 0 < normSq p j := by
    rw [normSq, Finset.sum_range_succ']
    simp
  exact Real.sqrt_pos.mpr (by positivity)

private theorem next (p : Params) (j : ℕ) :
    (root p (j+1))^2 = (root p j)^2 + ((p.betaG : ℝ)^(j+1))^2 := by
  simp only [root, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [normSq, Finset.sum_range_succ, normSq, mul_comm 2, pow_mul]
  push_cast
  rfl

/-- Splitting off a high digit preserves the full Gaussian exponent. -/
private theorem split_weight {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (r w z : ℝ) (h : b^2 = a^2 + w^2) :
    rho s z * rho (s*a) (r-w*z) =
      rho (s*b) r * rho (s*a/b) (z-r*w/b^2) := by
  unfold rho
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp
  rw [h]
  ring

/-- Gaussian mass with j free high digits and an exact integer radix sum r. -/
def slice (p : Params) (s : ℝ) : ℕ → ℤ → ℝ≥0∞
  | 0, r => rho s r
  | j+1, r => ∑' z : ℤ, rho s z * slice p s j (r - (p.betaG : ℤ)^(j+1) * z)

private theorem slice_mass {s : ℝ} (hs : 0 < s) (j : ℕ) (r : ℤ)
    (hw : ∀ k < j, 8 ≤ s * root p k / root p (k+1)) :
    Interval j (ENNReal.ofReal (s^j / root p j) * rho (s * root p j) r)
      (slice p s j r) := by
  induction j generalizing r with
  | zero => simp [Interval, slice, root, normSq]
  | succ j ih =>
    have ha := root_pos p j
    have hb := root_pos p (j+1)
    have id : ENNReal.ofReal (s^(j+1)/root p (j+1)) =
        ENNReal.ofReal (s^j/root p j) * ENNReal.ofReal (s * root p j / root p (j+1)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_succ]
      field_simp
    rw [slice, id, mul_right_comm]
    apply step (a := r * (p.betaG : ℝ)^(j+1) / (root p (j+1))^2) (hw j (Nat.lt_succ_self j))
    intro z
    have ht := ih (r - (p.betaG : ℤ)^(j+1) * z)
      (fun k hk => hw k (by omega))
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at ht
    rw [mul_assoc (ENNReal.ofReal _), ← split_weight hs ha hb _ _ _ (next p j)]
    constructor
    · convert mul_le_mul_right ht.1 (rho s z) using 1
      ring
    · convert mul_le_mul_right ht.2 (rho s z) using 1
      ring

/-- The sum of unnormalized digit weights on the coset of v modulo limb i.
Each tuple occurs once since the radix sum determines its lift. -/
def coset (p : Params) (s : ℝ) (i : Tower p) (v : ℤ) :=
  ∑' t : ℤ, slice p s (p.digitsPerLimb-1) (v + p.qPrimes.get i * t)

def expected (p : Params) (s : ℝ) (i : Tower p) :=
  ENNReal.ofReal (s^p.digitsPerLimb / p.qPrimes.get i)

theorem coset_mass (P : SpectralSampler.Profile p) (i : Tower p) (v : ℤ)
    (hw : ∀ e : Event p, 8 ≤ width P.gadget.s e) :
    Interval p.digitsPerLimb (expected p P.gadget.s i) (coset p P.gadget.s i v) := by
  obtain ⟨k,hk⟩ := P.ok.1
  let ix : Fin p.n := ⟨0, by rw [hk]; positivity⟩
  have hd : 0 < p.digitsPerLimb := by
    have h := P.ok.2.1.2.2.2.1
    exact Nat.div_pos (by omega) P.ok.2.2.1
  let j := p.digitsPerLimb-1
  let s := P.gadget.s
  let q : ℝ := p.qPrimes.get i
  have hs : 0 < s := by
    unfold s
    rw [P.widthEq]
    have := P.gadgetPos
    positivity
  have hq : 0 < q := by
    have h := (P.ok.2.1.2.2.2.2.2.2 _ (List.mem_append_left _ (p.qPrimes.get_mem i))).1.pos
    unfold q
    exact_mod_cast h
  have ha := root_pos p j
  have hl : 8 ≤ s * root p j / q := by
    simpa only [width, ite_true, s, root, j, q] using hw (i,ix,⟨0,hd⟩)
  have hd' : p.digitsPerLimb = j+1 := by unfold j; omega
  have id : expected p s i = ENNReal.ofReal (s^j/root p j) *
      ENNReal.ofReal (s * root p j / q) := by
    unfold expected
    rw [hd', pow_succ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change s^j*s/q = _
    field_simp
  change Interval p.digitsPerLimb (expected p s i) _
  rw [id, hd', coset]
  apply step (a := -(v : ℝ)/q) hl
  intro t
  have h := slice_mass (p := p) hs j (v + p.qPrimes.get i * t) (fun k h => by
    simpa only [s, root, width, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] using
      hw (i,ix,⟨k+1, by omega⟩))
  have eq : rho (s * root p j) ((v + (p.qPrimes.get i : ℤ) * t : ℤ) : ℝ) =
      rho (s * root p j / q) (t - -(v : ℝ)/q) := by
    push_cast
    change rho _ (v + q*t) = _
    unfold rho
    congr 2
    field_simp
    ring
  rw [eq] at h
  exact h

theorem small_limb (i : Tower small) (v : ℤ) :
    Interval small.digitsPerLimb (expected _ smallProfile.gadget.s i)
      (coset _ smallProfile.gadget.s i v) :=
  coset_mass smallProfile i v small_gpv_width

theorem noisy_limb (i : Tower smallNoisy) (v : ℤ) :
    Interval smallNoisy.digitsPerLimb (expected _ noisyProfile.gadget.s i)
      (coset _ noisyProfile.gadget.s i v) :=
  coset_mass noisyProfile i v noisy_gpv_width

theorem calendar_limb (i : Tower calendar) (v : ℤ) :
    Interval calendar.digitsPerLimb (expected _ calendarProfile.gadget.s i)
      (coset _ calendarProfile.gadget.s i v) :=
  coset_mass calendarProfile i v calendar_gpv_width

abbrev Lane (p : Params) := Tower p × Fin p.n

def joint (P : SpectralSampler.Profile p) (v : Compact.R p) :=
  ∏ k : Lane p, coset p P.gadget.s k.1 (((v k.2).val : ZMod (p.qPrimes.get k.1)).val : ℤ)

def scale (P : SpectralSampler.Profile p) :=
  ∏ k : Lane p, expected p P.gadget.s k.1

private theorem linear (n : ℕ) (hn : n ≤ 2^20) :
    ENNReal.ofReal (1-1/2^139) ≤ lower^n ∧ upper^n ≤ ENNReal.ofReal (1+1/2^139) := by
  have hr : (n : ℝ) ≤ 2^20 := by exact_mod_cast hn
  rw [lower, upper, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    rw [sub_eq_add_neg (1:ℝ) (1/2^160)]
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num) n)
    linarith
  · apply ENNReal.ofReal_le_ofReal
    have bound (j : ℕ) (hj : j ≤ 2^20) :
        (1+1/2^160 : ℝ)^j ≤ 1 + (j:ℝ)/2^159 := by
      induction j with
      | zero => norm_num
      | succ j ih =>
        have h : j ≤ 2^20 := by omega
        have he : (j:ℝ) ≤ 2^20 := by exact_mod_cast h
        rw [pow_succ, Nat.cast_succ]
        refine (mul_le_mul_of_nonneg_right (ih h) (by norm_num : (0:ℝ) ≤ 1+1/2^160)).trans ?_
        linarith
    exact (bound n hn).trans (by linarith)

/-- Uniform over syndrome polynomials. Each lane uses the actual CRT residue
and its own lift modulus. This is an unnormalized integer mass. -/
theorem joint_mass (P : SpectralSampler.Profile p) (v : Compact.R p)
    (hw : ∀ e : Event p, 8 ≤ width P.gadget.s e) (hn : p.n*p.tau ≤ 2^20) :
    joint P v ∈ Set.Icc (ENNReal.ofReal (1-1/2^139) * scale P)
      (ENNReal.ofReal (1+1/2^139) * scale P) := by
  let m := Fintype.card (Lane p)
  have h : p.digitsPerLimb * m = p.n * p.tau := by
    simp only [m, Tower, Fintype.card_prod, Fintype.card_fin, P.ok.2.2.2.2.2.1]
    ring
  obtain ⟨hl,hu⟩ := linear (p.digitsPerLimb*m) (by omega)
  constructor
  · refine (mul_le_mul_left hl (scale P)).trans ?_
    rw [pow_mul, show (lower ^ p.digitsPerLimb) ^ m =
      ∏ _ : Lane p, lower ^ p.digitsPerLimb by simp [m], scale, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun k _ => (coset_mass P _ _ hw).1
  · refine le_trans ?_ (mul_le_mul_left hu (scale P))
    rw [pow_mul, show (upper ^ p.digitsPerLimb) ^ m =
      ∏ _ : Lane p, upper ^ p.digitsPerLimb by simp [m], scale, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun k _ => (coset_mass P _ _ hw).2

theorem small_joint (v : Compact.R small) :
    joint smallProfile v ∈ Set.Icc (ENNReal.ofReal (1-1/2^139) * scale smallProfile)
      (ENNReal.ofReal (1+1/2^139) * scale smallProfile) :=
  joint_mass _ v small_gpv_width (by decide +kernel)

theorem noisy_joint (v : Compact.R smallNoisy) :
    joint noisyProfile v ∈ Set.Icc (ENNReal.ofReal (1-1/2^139) * scale noisyProfile)
      (ENNReal.ofReal (1+1/2^139) * scale noisyProfile) :=
  joint_mass _ v noisy_gpv_width (by decide +kernel)

theorem calendar_joint (v : Compact.R calendar) :
    joint calendarProfile v ∈ Set.Icc (ENNReal.ofReal (1-1/2^139) * scale calendarProfile)
      (ENNReal.ofReal (1+1/2^139) * scale calendarProfile) :=
  joint_mass _ v calendar_gpv_width (by decide +kernel)

end
end AdvancedEncryption.ExpLUT.Practical.LimbMass

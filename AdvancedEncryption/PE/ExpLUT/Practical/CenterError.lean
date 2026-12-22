import PE.ExpLUT.Practical.Smoothing
import CslibFrontier.Probability.PMF.Event

/-! Adaptive GPV center quantization. A third chain reflects every exact
center across the rounded center. Comparing both chains simultaneously
makes the one-step loss quadratic in the center displacement. -/
namespace AdvancedEncryption.ExpLUT.Practical.CenterError
open PreimageSampling GPV SigabaNeo.Lattices Cslib.Probability FinitePE
open ZLattice MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

private def L : ℝ := 1 - 1/2^127

def pt (a : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => a

def scalar {s : ℝ} (h : 0 < s) (a : ℝ) : PMF ℤ :=
  (discreteGaussian (perp B0) s h (pt a)).map fun z : perp B0 =>
    toInt (z : EuclideanSpace ℝ (Fin 1)) 0

theorem scalar_apply {s : ℝ} (h : 0 < s) (a : ℝ) (z : ℤ) :
    (scalar h a z).toReal = Real.exp (-Real.pi * ((z : ℝ) - a)^2 / s^2) /
      gaussianMass (perp B0) s (pt a) := by
  rw [scalar, PMF.map_apply, tsum_eq_single (ptZ z)]
  · rw [ite_eq_left (toInt_ptZ z).symm, discreteGaussian_apply_toReal]
    simp only [ProbabilityTheory.gaussianWeight, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      PiLp.sub_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, sq_abs]
    rfl
  · intro y hy
    exact ite_eq_right (fun e => hy ((eq_ptZ y).trans (congrArg ptZ e.symm)))

private theorem midpoint {s : ℝ} (h : 0 < s) (hs : 8 ≤ s) {a b : ℝ}
    (hab : |a-b| ≤ (2:ℝ)⁻¹^64) (z : ℤ) :
    L * (scalar h a z).toReal ≤
      Real.sqrt (scalar h b z).toReal * Real.sqrt (scalar h (2*a-b) z).toReal := by
  let w (t : ℝ) := Real.exp (-Real.pi * ((z : ℝ)-t)^2 / s^2)
  let m (t : ℝ) := gaussianMass (perp B0) s (pt t)
  let k := Real.exp (-Real.pi * (a-b)^2 / s^2)
  have mk (t : ℝ) : 0 < m t := gaussianMass_pos _ _ h _
  have wk (t : ℝ) : 0 < w t := Real.exp_pos _
  have hk : 0 < k := Real.exp_pos _
  have hd : 1 - 1/2^128 ≤ k := by
    have hsq : (a-b)^2 ≤ 1/2^128 := by
      have e := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs] at e
      exact e.trans (by norm_num)
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [sub_eq_add_neg, add_comm, add_le_add_iff_right]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul Real.pi_lt_four.le hsq (sq_nonneg _) (by norm_num)]
  have hL : 0 ≤ L := by norm_num [L]
  have low (t : ℝ) : L * (w a / m a) ≤ (k * w a) / m t := by
    rw [← mul_div_assoc, div_le_div_iff₀ (mk _) (mk _)]
    have hratio : m t ≤ (1+1/2^158) * m a :=
      (div_le_iff₀ (mk a)).mp (Smoothing.center_ratio hs (pt t) (pt a))
    calc
      _ ≤ L * w a * ((1+1/2^158) * m a) :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg hL (wk a).le)
      _ = (L * (1+1/2^158)) * w a * m a := by ring
      _ ≤ _ := by gcongr <;> first | exact (mk _).le | exact le_trans (by norm_num [L]) hd
  have id : (k * w a) * (k * w a) = w b * w (2*a-b) := by
    unfold k w
    simp only [← Real.exp_add]
    congr 1
    ring
  simp only [scalar_apply]
  change L * (w a / m a) ≤ Real.sqrt (w b / m b) * Real.sqrt (w (2*a-b) / m (2*a-b))
  rw [← Real.sqrt_mul (div_nonneg (wk _).le (mk _).le)]
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  refine (mul_le_mul (low b) (low (2*a-b))
    (mul_nonneg hL (div_nonneg (wk _).le (mk _).le))
    (div_nonneg (mul_nonneg hk.le (wk _).le) (mk _).le)).trans ?_
  rw [div_mul_div_comm, id, div_mul_div_comm]

variable {p : Params}

private def mass {α : Type} (P : PMF α) (E : Set α) := (P.toOuterMeasure E).toReal

private theorem bind_sum {α β : Type} (P : PMF α) (f : α → PMF β) (E : Set β) :
    HasSum (fun i => (P i).toReal * mass (f i) E) (mass (P.bind f) E) := by
  have ht := PMF.toOuterMeasure_ne_top (P.bind f) E
  unfold mass
  rw [PMF.toOuterMeasure_bind_apply] at ht ⊢
  rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ht)]
  simpa only [ENNReal.toReal_mul] using ENNReal.hasSum_toReal ht

private theorem comparison {a b : Event p → Draws p → PMF ℤ}
    {r : Event p → Draws p → PMF ℤ}
    (h : ∀ e d z, L * (a e d z).toReal ≤
      Real.sqrt (b e d z).toReal * Real.sqrt (r e d z).toReal)
    (es : List (Event p)) (d : Draws p) (E : Set (Draws p))
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2*u*v*L^es.length * mass (steps a es d) E ≤
      u^2 * mass (steps b es d) E + v^2 * mass (steps r es d) E := by
  have hL : 0 ≤ L := by norm_num [L]
  induction es generalizing d u v with
  | nil =>
    simp only [steps, List.length_nil, pow_zero, mul_one, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (u-v)]) ENNReal.toReal_nonneg
  | cons e es ih =>
    simp only [steps, List.length_cons, pow_succ L]
    refine hasSum_le ?_ ((bind_sum _ _ _).mul_left _)
      (((bind_sum _ _ _).mul_left _).add ((bind_sum _ _ _).mul_left _))
    intro z
    let y := write e d z
    have t := ih y (u * Real.sqrt (b e d z).toReal) (v * Real.sqrt (r e d z).toReal)
      (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_pow,
      Real.sq_sqrt ENNReal.toReal_nonneg] at t
    simp only [mul_assoc] at t ⊢
    refine le_trans ?_ t
    have hmass : 0 ≤ mass (steps a es y) E := ENNReal.toReal_nonneg
    convert mul_le_mul_of_nonneg_left (h e d z)
      (show 0 ≤ 2*u*v*L^es.length * mass (steps a es y) E by positivity) using 1 <;>
      unfold y <;> ring

private theorem tv {a b r : Event p → Draws p → PMF ℤ}
    (h : ∀ e d z, L * (a e d z).toReal ≤
      Real.sqrt (b e d z).toReal * Real.sqrt (r e d z).toReal)
    (es : List (Event p)) (hn : es.length ≤ 2^20) (d : Draws p) :
    CloseTo (steps a es d) (steps b es d) (ENNReal.ofReal (1/2^51)) := by
  have hL : 1 - 1/2^107 ≤ L^es.length := by
    have hi : (es.length : ℝ) ≤ 2^20 := by exact_mod_cast hn
    unfold L
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num) es.length)
    linarith
  intro E
  have comp (A : PMF (Draws p)) : mass A E + mass A Eᶜ = 1 :=
    PMF.toOuterMeasure_toReal_add_compl _ _
  have upper (A : PMF (Draws p)) : mass A E ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one A E)).trans
      ENNReal.toReal_one.le
  have ne (A : PMF (Draws p)) (F : Set (Draws p)) : 0 ≤ mass A F := ENNReal.toReal_nonneg
  have t (F : Set (Draws p)) (u : ℝ) (hu : 0 ≤ u) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL
      (show 0 ≤ 2*u*1 by positivity)) (ne (steps a es d) F)).trans
        (comparison h es d F u 1 hu (by norm_num))
  rw [← ENNReal.toReal_le_toReal (PMF.toOuterMeasure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num)]
  change mass _ _ ≤ mass _ _ + _
  linarith only [t E (1+1/2^52) (by norm_num), t Eᶜ 1 (by norm_num),
    comp (steps a es d), comp (steps b es d), comp (steps r es d),
    upper (steps b es d), upper (steps a es d)]

/-- Exact rational centers, evaluated before truncation toward zero. -/
def exactCenter (v : Compact.R p) (e : Event p) (d : Draws p) : ℝ :=
  let (i, k, j) := e
  let l := p.qPrimes.get i
  if j.val = 0 then
    Int.cast (R := ℝ) (-(((v k).val : ZMod l).val : ℤ)) / l
  else
    let r := liftValue v d i k - ∑ b : Place p, (p.betaG : ℤ)^b.val * d.a i b k
    ((r * (p.betaG : ℤ)^j.val : ℤ) : ℝ) / normSq p j.val

private theorem trunc (a : ℤ) (b : ℕ) :
    |FixedPoint.decode 64 ((a * 2^64).tdiv b) - (a : ℝ) / b| ≤ (2:ℝ)⁻¹^64 := by
  by_cases hb : b = 0
  · norm_num [hb, FixedPoint.decode]
  have ht := FixedPoint.div_error 64 a b (by exact_mod_cast hb)
  simpa only [FixedPoint.div, FixedPoint.decode, Int.cast_natCast,
    div_div_div_cancel_right₀ (by norm_num : (2:ℝ)^64 ≠ 0)] using ht

theorem center_error (v : Compact.R p) (e : Event p) (d : Draws p) :
    |FixedPoint.decode 64 (center v 64 e d) - exactCenter v e d| ≤ (2:ℝ)⁻¹^64 := by
  unfold center exactCenter
  dsimp only
  split <;> exact trunc _ _

def exactTranscript (C : Config p) : Transcript p := fun v =>
  steps (fun e d => scalar (positive C e) (exactCenter v e d)) (schedule p) ⟨0, 0⟩

theorem sampleG_center (P : SpectralSampler.Profile p) (hf : P.gadget.f = 64)
    (hw : ∀ e : Event p, 8 ≤ width P.gadget.s e) (hn : p.n*p.tau ≤ 2^20) (v : Compact.R p) :
    CloseTo (sampleG P.ok (reference P.gadget) v)
      (sampleG P.ok (exactTranscript P.gadget) v) (ENNReal.ofReal (1/2^51)) := by
  unfold sampleG reference exactTranscript
  rw [hf]
  exact (tv (r := fun e d => scalar (positive P.gadget e)
    (2 * FixedPoint.decode 64 (center v 64 e d) - exactCenter v e d))
    (fun e d z => midpoint (positive P.gadget e) (hw e) (center_error v e d) z)
    (schedule p) (by rwa [schedule_length P.ok]) ⟨0,0⟩).map (finish P.ok v)

theorem small_center (v : Compact.R small) :
    CloseTo (sampleG smallProfile.ok (reference smallProfile.gadget) v)
      (sampleG smallProfile.ok (exactTranscript smallProfile.gadget) v) (ENNReal.ofReal (1/2^51)) :=
  sampleG_center _ rfl small_gpv_width (by decide +kernel) v

theorem noisy_center (v : Compact.R smallNoisy) :
    CloseTo (sampleG noisyProfile.ok (reference noisyProfile.gadget) v)
      (sampleG noisyProfile.ok (exactTranscript noisyProfile.gadget) v) (ENNReal.ofReal (1/2^51)) :=
  sampleG_center _ rfl noisy_gpv_width (by decide +kernel) v

theorem calendar_center (v : Compact.R calendar) :
    CloseTo (sampleG calendarProfile.ok (reference calendarProfile.gadget) v)
      (sampleG calendarProfile.ok (exactTranscript calendarProfile.gadget) v) (ENNReal.ofReal (1/2^51)) :=
  sampleG_center _ rfl calendar_gpv_width (by decide +kernel) v

end
end AdvancedEncryption.ExpLUT.Practical.CenterError

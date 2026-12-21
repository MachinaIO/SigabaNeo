import PE.ExpLUT.Practical.ConvolutionChecks
import PE.ExpLUT.Practical.AnchorCutoff

/-! The ideal coset law is a normalized restriction of a projected
integer Gaussian. We compare all syndrome masses before conditioning.
Translating a single large integer coordinate moves the whole fiber into
one other fiber, without paying the reciprocal of its tiny mass. -/
namespace AdvancedEncryption.ExpLUT.Practical.AnchorTail
open Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open SpectralSampler ConcreteTV Extension
open _root_.AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable {p : Params} [NeZero p.q] (I : Input p)

/-- All syndrome masses are compared to the requested syndrome. -/
def Flat : Prop := ∀ v : R p,
  (targetBase p).toOuterMeasure {x | row I x = v} ≤
    ENNReal.ofReal (1 + 5*ε) * (targetBase p).toOuterMeasure (fiber I)

theorem mass_upper (P : SpectralSampler.Profile p) {u : ℝ≥0∞} (hd : GadgetDensity I P u)
    (A : PMF (Column p)) (v : R p) :
    (convolution I.T A (gadgetBase (scheme I P))).toOuterMeasure {x | row I x = v} ≤
      densityUpper * u := by
  rw [convolution, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' y, A y * (densityUpper * u) := by
      refine tsum_le_tsum fun y => mul_le_mul_right ?_ _
      rw [PMF.toOuterMeasure_map_apply]
      refine le_trans (MeasureTheory.measure_mono ?_) (syndrome_mass I P hd (v - row I y)).2
      intro z hz
      change row I (y + stack I.T z) = v at hz
      rw [row_add, row_stack] at hz
      exact (eq_sub_iff_add_eq').mpr hz
    _ = _ := by rw [ENNReal.tsum_mul_right, A.tsum_coe, one_mul]

theorem flat_of_convolution (P : SpectralSampler.Profile p) {u : ℝ≥0∞}
    (hd : GadgetDensity I P u)
    (hc : ∀ x, convolution I.T (P.reference I.T) (gadgetBase (scheme I P)) x ∈
      Set.Icc (ENNReal.ofReal (1-ε) * targetBase p x) (densityUpper * targetBase p x)) :
    Flat I := by
  have hlo := target_mass I P hd (fun x _ => (hc x).2)
  have hpos : 0 < 1 - ε := by norm_num [ε]
  intro v
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos).ne'
    ENNReal.ofReal_ne_top).mp
  calc
    _ ≤ (convolution I.T (P.reference I.T) (gadgetBase (scheme I P))).toOuterMeasure
        {x | row I x = v} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ {x | row I x = v}
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        exact (hc x).1
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    _ ≤ densityUpper * u := mass_upper I P hd _ v
    _ ≤ ENNReal.ofReal (1-ε) * (ENNReal.ofReal (1+5*ε) * (ENNReal.ofReal (1-ε) * u)) := by
      rw [← mul_assoc, ← mul_assoc, densityUpper, ← ENNReal.ofReal_mul hpos.le,
        ← ENNReal.ofReal_mul (by norm_num [ε])]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num [ε])) _
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right hlo _) _

section Translation
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bump (i : ι) (c : ℤ) : ι → ℤ := fun j => if j = i then c else 0

theorem drop_square (x : ι → ℤ) (i : ι) (c : ℤ) (hx : c*c ≤ x i*c) :
    realVec (x - bump i c) ⬝ᵥ realVec (x - bump i c) + (c:ℝ)^2 ≤ realVec x ⬝ᵥ realVec x := by
  have he : (c:ℝ)*c ≤ (x i:ℝ)*c := by exact_mod_cast hx
  unfold dotProduct
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => realVec x j * realVec x j) (Finset.mem_univ i)]
  have hrest (j : ι) (hj : j ∈ Finset.univ.erase i) :
      realVec (x - bump i c) j * realVec (x - bump i c) j = realVec x j * realVec x j := by
    simp [realVec, bump, (Finset.mem_erase.mp hj).1]
  rw [Finset.sum_congr rfl hrest, add_assoc]
  apply add_le_add_right
  simp only [realVec, Pi.sub_apply, bump, ite_true, Int.cast_sub]
  nlinarith

theorem exp_cut : Real.exp (-(169/8)) ≤ 7/10^10 := by
  have hl := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 21
  rw [show (169:ℝ)/8 = (21:ℕ)*1 + 1/8 by norm_num, Real.exp_neg, Real.exp_add, Real.exp_nat_mul]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have h := mul_le_mul hl (Real.add_one_le_exp (1/8)) (by norm_num) (by positivity)
  nlinarith

theorem translate_weight {s : ℚ} (hs : 0 < s) (x : ι → ℤ) (i : ι) (c : ℤ)
    (hc : 169 * variance s ≤ 4 * (c:ℝ)^2) (hx : c*c ≤ x i*c) :
    sphereLaw ι hs x ≤ ENNReal.ofReal (7/10^10) * sphereLaw ι hs (x - bump i c) := by
  rw [sphereLaw_apply, sphereLaw_apply, ← mul_assoc]
  apply mul_le_mul_left
  simp only [spherical, Convolution.kernel, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7/10^10)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_cut (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hd := drop_square x i c hx
  have hv := variance_pos hs
  field_simp
  linarith

end Translation

omit [NeZero p.q] in
theorem project_add (x y : Coordinate p → ℤ) :
    projectCol (x+y) = projectCol x + projectCol y := by
  ext a i <;> simp [projectCol, pack]

/-- An integer shift works before reduction, including inputs with wraps. -/
theorem shifted_mass (hs : 0 < p.sigma) (hf : Flat I)
    (i : Coordinate p) (c : ℤ) (hc : 169 * variance p.sigma ≤ 4 * (c:ℝ)^2) :
    (sphereLaw (Coordinate p) hs).toOuterMeasure
      {x | projectCol x ∈ fiber I ∧ c*c ≤ x i*c} ≤
    ENNReal.ofReal (1/1400000000) * (targetBase p).toOuterMeasure (fiber I) := by
  let q := sphereLaw (Coordinate p) hs
  let b := bump i c
  let v := I.u - row I (projectCol b)
  let s : Set (Coordinate p → ℤ) := {x | projectCol x ∈ fiber I ∧ c*c ≤ x i*c}
  let t := {x | row I (projectCol x) = v}
  calc
    _ ≤ ENNReal.ofReal (7/10^10) * q.toOuterMeasure t := by
      change q.toOuterMeasure s ≤ _
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
        ← (Equiv.subRight b).tsum_eq (t.indicator ⇑q), ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ s
      · have hm : Equiv.subRight b x ∈ t := by
          change row I (projectCol (x-b)) = I.u - row I (projectCol b)
          rw [eq_sub_iff_add_eq, ← row_add, ← project_add, sub_add_cancel]
          exact hx.1
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hm]
        exact translate_weight hs x i c hc hx.2
      · rw [Set.indicator_of_notMem hx]
        exact zero_le
    _ = ENNReal.ofReal (7/10^10) * (targetBase p).toOuterMeasure {x | row I x = v} := by
      rw [← project_target hs, PMF.toOuterMeasure_map_apply]
      rfl
    _ ≤ _ := by
      refine le_trans (mul_le_mul_right (hf v) _) ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num [ε])) _

def step (p : Params) (positive : Bool) : ℤ :=
  if positive then (p.keyCutoff:ℤ) + 1 else -((p.keyCutoff:ℤ) + 1)

omit [NeZero p.q] in
theorem step_size (h : p.AlgOK) (b : Bool) :
    169 * variance p.sigma ≤ 4 * (step p b : ℝ)^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_,_,_,_,_,_,_,ht⟩ := h
  have hq : (13:ℝ) * p.sigma / 2 < p.keyCutoff + (1:ℝ) := by exact_mod_cast ht
  have hr := pow_le_pow_left₀ (by positivity) hq.le 2
  cases b <;> simp [variance, step] <;> nlinarith

theorem detects (x : Coordinate p → ℤ) (hx : ¬boundedColumn (projectCol x)) :
    ∃ ib : Coordinate p × Bool, step p ib.2 * step p ib.2 ≤ x ib.1 * step p ib.2 := by
  have he : ∃ i, p.keyCutoff < (x i).natAbs := by
    by_contra! ha
    apply hx
    intro j k
    refine Fin.addCases (m := p.mBar) (n := p.tau) (motive := fun j =>
      zabs (Fin.addCases (projectCol x).1 (projectCol x).2 j k) ≤ p.keyCutoff) ?_ ?_ j
    · intro a
      rw [Fin.addCases_left]
      exact (zabs_intCast_le (q := p.q) _).trans (ha (.inl a,k))
    · intro a
      rw [Fin.addCases_right]
      exact (zabs_intCast_le (q := p.q) _).trans (ha (.inr a,k))
  obtain ⟨i,hi⟩ := he
  by_cases h : 0 ≤ x i
  · refine ⟨(i,true), ?_⟩
    simp only [step, ite_true]
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  · refine ⟨(i,false), ?_⟩
    simp only [step, Bool.false_eq_true, ite_false]
    exact mul_le_mul_of_nonpos_right (by omega) (by omega)

def charge (p : Params) := ENNReal.ofReal (((p.mB:ℝ)*p.n*2)/1400000000)

theorem unnormalized (h : p.AlgOK) (hf : Flat I) :
    (targetBase p).toOuterMeasure ({x | ¬boundedColumn x} ∩ fiber I) ≤
      charge p * (targetBase p).toOuterMeasure (fiber I) := by
  have hs : 0 < p.sigma := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs,_⟩ := h
    exact hs
  let s := fun ib : Coordinate p × Bool =>
    {x : Coordinate p → ℤ | projectCol x ∈ fiber I ∧
      step p ib.2 * step p ib.2 ≤ x ib.1 * step p ib.2}
  have hsub : projectCol ⁻¹' ({x | ¬boundedColumn x} ∩ fiber I) ⊆ ⋃ ib, s ib := by
    intro x hx
    obtain ⟨ib, hi⟩ := detects x hx.1
    exact Set.mem_iUnion.mpr ⟨ib, hx.2, hi⟩
  let q := sphereLaw (Coordinate p) hs
  have he : q.toOuterMeasure (projectCol ⁻¹' ({x | ¬boundedColumn x} ∩ fiber I)) =
      (targetBase p).toOuterMeasure ({x | ¬boundedColumn x} ∩ fiber I) := by
    rw [← project_target hs, PMF.toOuterMeasure_map_apply]
  rw [← he]
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_iUnion_fintype_le _ s).trans ?_)
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun ib _ => shifted_mass I hs hf ib.1 (step p ib.2) (step_size h ib.2))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  simp only [Coordinate, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  unfold charge Params.mB
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv, one_mul]
  exact le_rfl

/-- Failure probability for the ideal law, after conditioning on the full
syndrome. No independence of the coordinates after conditioning is needed. -/
theorem ideal_failure (h : p.AlgOK) (hf : Flat I) :
    ((ideal I h).map some).toOuterMeasure (badColumn p) ≤ charge p := by
  have hset : some ⁻¹' badColumn p = {x | ¬boundedColumn x} := by
    ext x
    simp only [Set.mem_preimage, badColumn, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  let q := targetBase p
  let F := fiber I
  let E := {x : Column p | ¬boundedColumn x}
  have hpos : q.toOuterMeasure F ≠ 0 := by
    obtain ⟨x,hx,hs⟩ := target_nonempty I h
    have hl := MeasureTheory.measure_mono (μ := q.toOuterMeasure) (Set.singleton_subset_iff.mpr hx)
    rw [PMF.toOuterMeasure_apply_singleton] at hl
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hs)) hl).ne'
  rw [PMF.toOuterMeasure_map_apply, hset]
  have eq : (ideal I h).toOuterMeasure E =
      q.toOuterMeasure (E ∩ F) * (q.toOuterMeasure F)⁻¹ := by
    rw [ideal, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
        ← Set.indicator_indicator, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, ← Set.indicator_indicator, Set.indicator_of_notMem hx, zero_mul]
  rw [eq]
  refine (mul_le_mul_left (unnormalized I h hf) _).trans ?_
  change charge p * q.toOuterMeasure F * (q.toOuterMeasure F)⁻¹ ≤ _
  rw [mul_assoc, ENNReal.mul_inv_cancel hpos (PMF.toOuterMeasure_ne_top _ _), mul_one]

theorem output_failure (P : SpectralSampler.Profile p) (D : BlockSampler.Tables p)
    (hf : Flat I)
    (htv : CloseTo (FiniteSampler.column I P D).law ((ideal I P.ok).map some)
      (ENNReal.ofReal (bound p))) :
    (BlockSampler.output I P D).toOuterMeasure (badColumn p) ≤ charge p + ENNReal.ofReal (bound p) := by
  rw [← FiniteSampler.column_law]
  exact (htv _).trans (add_le_add_left (ideal_failure I P.ok hf) _)

#print axioms flat_of_convolution
#print axioms shifted_mass
#print axioms ideal_failure
#print axioms output_failure
end
end AdvancedEncryption.ExpLUT.Practical.AnchorTail

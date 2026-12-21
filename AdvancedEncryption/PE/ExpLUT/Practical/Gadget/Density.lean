import PE.ExpLUT.Practical.Gadget.Projection

/-! Pointwise comparison after projection. First keep the common factor
from the limb scale. Summing over the partition into syndromes then converts
this factor to the reciprocal cardinality of the syndrome space. -/
namespace AdvancedEncryption.ExpLUT.Practical.Gadget
open PreimageSampling GPV CenterError Compact SpectralSampler LimbMass ConcreteTV
open SigabaNeo.Lattices ZLattice
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
variable {p : Params}

private theorem scalar_bound {s : ℝ} (hp : 0 < s) (hs : 8 ≤ s) (a : ℝ) (z : ℤ) :
    lower * ENNReal.ofReal s * scalar hp a z ≤ rho s (z-a) ∧
    rho s (z-a) ≤ upper * ENNReal.ofReal s * scalar hp a z := by
  have hm := gaussianMass_pos (perp B0) s hp (pt a)
  have he : rho s (z-a) = ENNReal.ofReal (gaussianMass (perp B0) s (pt a)) * scalar hp a z := by
    rw [mul_comm, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), scalar_apply,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hm.ne']
    rfl
  have hb := Smoothing.shifted hs (pt a)
  rw [Smoothing.unit_covolume, div_one, Set.mem_Icc] at hb
  rw [he, lower, upper, mul_comm _ (ENNReal.ofReal s), mul_comm _ (ENNReal.ofReal s),
    ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hp.le]
  exact ⟨mul_le_mul_left (ENNReal.ofReal_le_ofReal hb.1) _,
    mul_le_mul_left (ENNReal.ofReal_le_ofReal hb.2) _⟩

theorem card_events (h : p.AlgOK) : Fintype.card (Event p) = p.n * p.tau := by
  simp only [Event,Tower,Place,Fintype.card_prod,Fintype.card_fin,h.2.2.2.2.2.1]
  ring

theorem path_bounds (P : Profile p) (hw : ∀ e : Event p, 8 ≤ width P.gadget.s e)
    (v : R p) (y : Path p) :
    lower^(p.n*p.tau) * unitMass P * (∏ e, pathProb P v y e) ≤
      (∏ e, single P (complete P.ok v y e)) ∧
    (∏ e, single P (complete P.ok v y e)) ≤
      upper^(p.n*p.tau) * unitMass P * (∏ e, pathProb P v y e) := by
  have eq (e : Event p) :
      lower * ENNReal.ofReal (width P.gadget.s e) * pathProb P v y e ≤ numerator P v y e ∧
      numerator P v y e ≤ upper * ENNReal.ofReal (width P.gadget.s e) * pathProb P v y e :=
    scalar_bound (positive P.gadget e) (hw e) _ _
  have hl := Finset.prod_le_prod (s := Finset.univ) (fun e _ => (eq e).1)
  have hu := Finset.prod_le_prod (s := Finset.univ) (fun e _ => (eq e).2)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    card_events P.ok, widths_prod] at hl hu
  simp only [single, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, card_events P.ok, ← numerator_prod, unitMass]
  constructor
  · convert mul_le_mul_left hl ((ENNReal.ofReal (Mz P.gadget.s))⁻¹ ^ (p.n*p.tau)) using 1
    ring
  · convert mul_le_mul_left hu ((ENNReal.ofReal (Mz P.gadget.s))⁻¹ ^ (p.n*p.tau)) using 1
    ring

theorem projected_bounds [NeZero p.q] (I : Input p) (P : Profile p)
    (hw : ∀ e : Event p, 8 ≤ width P.gadget.s e) (z : Digits p) :
    lower^(p.n*p.tau) * unitMass P * exactG P (G z) z ≤ gadgetBase (scheme I P) z ∧
    gadgetBase (scheme I P) z ≤ upper^(p.n*p.tau) * unitMass P * exactG P (G z) z := by
  rw [base_paths, exact_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  constructor
  · refine tsum_le_tsum fun y => ?_
    split
    · exact (path_bounds P hw (G z) y).1
    · simp
  · refine tsum_le_tsum fun y => ?_
    split
    · exact (path_bounds P hw (G z) y).2
    · simp

private theorem distortion (n : ℕ) (hn : n ≤ 2^20) :
    densityLower * upper^n ≤ lower^n ∧ upper^n ≤ densityUpper * lower^n := by
  have hr : (n:ℝ) ≤ 2^20 := by exact_mod_cast hn
  have hl : (1:ℝ)-1/2^139 ≤ (1-1/2^160)^n := by
    rw [sub_eq_add_neg (1:ℝ) (1/2^160)]
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num) n)
    linarith
  have bound (j : ℕ) (hj : j ≤ 2^20) : (1+1/2^160 : ℝ)^j ≤ 1 + (j:ℝ)/2^159 := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have h : j ≤ 2^20 := by omega
      have he : (j:ℝ) ≤ 2^20 := by exact_mod_cast h
      rw [pow_succ, Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_right (ih h) (by norm_num : (0:ℝ) ≤ 1+1/2^160)).trans ?_
      linarith
  have hu : (1+1/2^160:ℝ)^n ≤ 1+1/2^139 := (bound n hn).trans (by linarith)
  rw [densityLower, densityUpper, upper, lower, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num [ε]),
    ← ENNReal.ofReal_mul (by norm_num [ε])]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hu (by norm_num [ε] : 0 ≤ 1-ε/4)).trans
      (le_trans (by norm_num [ε]) hl)
  · apply ENNReal.ofReal_le_ofReal
    exact hu.trans ((le_trans (by norm_num [ε])
      (mul_le_mul_of_nonneg_left hl (by norm_num [ε] : 0 ≤ 1+ε/4))))

/-- Every exact transcript is supported in the fiber it was generated for. -/
private theorem sum_fibers [NeZero p.q] (P : Profile p) :
    (∑' z : Digits p, exactG P (G z) z) = (p.q:ℝ≥0∞)^p.n := by
  have eq (z : Digits p) : exactG P (G z) z = ∑' v, exactG P v z := by
    symm
    apply tsum_eq_single
    intro v hv
    exact (PMF.apply_eq_zero_iff _ _).mpr (fun hz => hv (sampleG_exact P.ok _ v hz).symm)
  simp_rw [eq]
  rw [tsum_comm]
  simp_rw [PMF.tsum_coe]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Compact.R, Poly, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]

def uniformMass (p : Params) : ℝ≥0∞ := ((p.q:ℝ≥0∞)^p.n)⁻¹

private theorem average [NeZero p.q] (I : Input p) (P : Profile p)
    (hw : ∀ e : Event p, 8 ≤ width P.gadget.s e) :
    lower^(p.n*p.tau) * unitMass P ≤ uniformMass p ∧
    uniformMass p ≤ upper^(p.n*p.tau) * unitMass P := by
  have hl := tsum_le_tsum (fun z => (projected_bounds I P hw z).1)
  have hu := tsum_le_tsum (fun z => (projected_bounds I P hw z).2)
  rw [ENNReal.tsum_mul_left, sum_fibers, PMF.tsum_coe] at hl
  rw [ENNReal.tsum_mul_left, sum_fibers, PMF.tsum_coe] at hu
  have hn : (p.q:ℝ≥0∞)^p.n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))
  have ht : (p.q:ℝ≥0∞)^p.n ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have he : uniformMass p * (p.q:ℝ≥0∞)^p.n = 1 := ENNReal.inv_mul_cancel hn ht
  exact ⟨(ENNReal.mul_le_mul_iff_left hn ht).mp (hl.trans he.ge),
    (ENNReal.mul_le_mul_iff_left hn ht).mp (he.le.trans hu)⟩

/-- Pointwise, including every wrap modulo the full q, with common scale q⁻ⁿ. -/
theorem density [NeZero p.q] (I : Input p) (P : Profile p)
    (hw : ∀ e : Event p, 8 ≤ width P.gadget.s e) (hn : p.n*p.tau ≤ 2^20) :
    GadgetDensity I P (uniformMass p) := by
  obtain ⟨hl,hu⟩ := average I P hw
  obtain ⟨ha,hb⟩ := distortion _ hn
  constructor
  · intro z
    refine le_trans ?_ (projected_bounds I P hw z).1
    apply mul_le_mul_left
    refine (mul_le_mul_right hu _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left ha _
  · intro z
    refine (projected_bounds I P hw z).2.trans ?_
    apply mul_le_mul_left
    refine (mul_le_mul_left hb _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right hl _

end
end AdvancedEncryption.ExpLUT.Practical.Gadget

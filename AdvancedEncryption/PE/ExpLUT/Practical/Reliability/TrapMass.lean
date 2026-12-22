import PE.ExpLUT.Practical.Reliability.TrapRanks

/-! Sharp product comparison between the actual quantized law and the
symmetric marginal with certified moments, for arbitrary trapdoor events. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace TrapLaw

/-- The true finite marginal, indexed by the signed coefficient plus 60. -/
def actual := (fair db).map tag

theorem first_cut (y : ℕ) (hy : y ≤ 2^64) :
    chance (fair db) (fun w => (headCoins w).1.val < y) = (y : ℝ≥0∞) / (2^64:ℕ) := by
  let f := fun w : Tape => decide ((headCoins w).1.val < y)
  have he : (fair db).map f = (fair 64).map (low y) := by
    have eq := slot_law (N := db) (a := 0) (n := 64) (by decide)
    rw [← eq, PMF.map_comp]
    apply PMF.map_congr_on_support
    intro w hw
    simp only [f, low, Function.comp_apply, head_value w
      (BitString.length_of_mem_support_uniformList hw)]
  have h : {w | (headCoins w).1.val < y} = f ⁻¹' {true} := by ext; simp [f]
  rw [chance,h, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, he]
  exact low_mass y hy

def cdf (j : ℕ) := chance (fair db) (fun w => pos w < j)

theorem cdf_eq (j : ℕ) (hj : j ≤ 121) :
    cdf j = (cutoff (running j) : ℝ≥0∞) / (2^64:ℕ) := by
  rw [cdf, chance_eq _ (below j hj)]
  exact first_cut _ (cutoff_le _ hj)

theorem single_rank (i : Fin 121) :
    cdf (index i.val) + actual i = cdf (index i.val+1) := by
  have he (w : Tape) : tag w = i ↔ pos w = index i.val := by
    constructor
    · rintro rfl
      exact (index_point (pos_lt w)).symm
    · intro h
      apply Fin.ext
      change point (pos w) = _
      rw [h,point_index i.isLt]
  rw [actual, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  unfold cdf chance
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← tsum_add]
  refine tsum_congr fun w => ?_
  by_cases hs : pos w < index i.val
  · simp [he,hs,hs.ne,hs.le]
  by_cases eq : pos w = index i.val
  · simp [he,eq]
  simp [hs,he,eq,show ¬pos w ≤ index i.val by omega]

theorem rank_cap (i : Fin 121) :
    actual i ≤ (cap i.val : ℝ≥0∞) / (2^64:ℕ) := by
  have h := index_lt i.isLt
  have he := (scan_sound (i := 0) (n := 121) certificate).2 _ (Nat.zero_le _) h
  rw [point_index i.isLt] at he
  have hfin : cdf (index i.val) ≠ ∞ := PMF.toOuterMeasure_ne_top _ _
  rw [← ENNReal.add_le_add_iff_left hfin, single_rank, cdf_eq _ h, cdf_eq _ h.le,
    ← ENNReal.add_div, ← Nat.cast_add]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr he) _

def ratio : ℝ≥0∞ := (denom:ℝ≥0∞) / (2^64:ℕ)

/-- A relative inequality preserves small event probabilities over the full
array of coefficients. There is no additive charge per coordinate. -/
theorem dominated (i : Fin 121) : actual i ≤ ratio * symmetric i := by
  refine (rank_cap i).trans_eq ?_
  have hd : (denom:ℝ≥0∞) ≠ 0 := by norm_num [denom]
  rw [ratio, symm_apply, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  conv_lhs => rw [← one_mul ((cap i.val:ℝ≥0∞) * _),
    ← ENNReal.mul_inv_cancel hd (ENNReal.natCast_ne_top _)]
  ac_rfl

def overhead := ENNReal.ofReal (1+1/10^9)

theorem small_ratio (N : ℕ) (hN : N ≤ 265*30*32768) : ratio^N ≤ overhead := by
  let x : ℝ := 22/denom
  have hx : 0 < 1-x := by norm_num [x,denom]
  have h : 1 - (265*30*32768:ℝ)*x ≤ (1-x)^N := by
    have hn : (N:ℝ) ≤ 265*30*32768 := by exact_mod_cast hN
    have hb := one_add_mul_le_pow (by norm_num [x,denom] : -2 ≤ -x) N
    rw [← sub_eq_add_neg] at hb
    have he : 0 ≤ x := by norm_num [x,denom]
    exact le_trans (by nlinarith only [hn,he]) hb
  have hr : ratio = ENNReal.ofReal ((1-x)⁻¹) := by
    rw [ratio, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    norm_num [x,denom]
  rw [hr, ← ENNReal.ofReal_pow (by positivity), inv_pow]
  apply ENNReal.ofReal_le_ofReal
  apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
  have : 1 ≤ (1 - (265*30*32768:ℝ)*x) * (1+1/10^9) := by norm_num [x,denom]
  rw [mul_comm (1+1/(10:ℝ)^9)]
  exact this.trans (mul_le_mul_of_nonneg_right h (by norm_num))

open AdmissionRisk

theorem product_bound (p : Params) (hN : p.mBar*p.tau*p.n ≤ 265*30*32768)
    (z : Index p → Fin 121) :
    (PMF.pi fun _ : Index p => actual) z ≤
      overhead * (PMF.pi fun _ : Index p => symmetric) z := by
  rw [PMF.pi_apply,PMF.pi_apply]
  refine le_trans (Finset.prod_le_prod (s := Finset.univ) (fun i _ => dominated (z i))) ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hc : Fintype.card (Index p) = p.mBar*p.tau*p.n := by
    simp [Index, Nat.mul_assoc]
  rw [hc]
  exact mul_le_mul_of_nonneg_right (small_ratio _ hN) bot_le

theorem array_bound (p : Params) (hN : p.mBar*p.tau*p.n ≤ 265*30*32768) (E : Set (Trap p)) :
    (AdmissionRisk.law p actual).toOuterMeasure E ≤
      overhead * (AdmissionRisk.law p symmetric).toOuterMeasure E := by
  unfold AdmissionRisk.law
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  by_cases h : z ∈ AdmissionRisk.assemble p ⁻¹' E
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    exact product_bound p hN z
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,mul_zero]

#print axioms rank_cap
#print axioms dominated
#print axioms array_bound
end TrapLaw
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

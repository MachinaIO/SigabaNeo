import PE.ExpLUT.Practical.Stability.Centers
import PE.ExpLUT.Practical.Stability.Hybrid

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Couple all residues to full white seeds. A single bad-seed event pays
for every wrap outside the centered decoding interval. -/
open SigabaNeo.Lattices SamplerError PreimageSampling SpectralSampler

def grid : ℚ := 2^48
theorem grid_pos : 0 < grid := by norm_num [grid]

def radius : ℕ := 24 * 2^48
def good (κ : Type) := {z : κ → ℤ | ∀ i, (z i).natAbs ≤ radius}

theorem seed_tail (hn : Fintype.card κ ≤ 2^24) :
    (sphereLaw κ grid_pos).toOuterMeasure (good κ)ᶜ ≤ ENNReal.ofReal (1/2^96) := by
  classical
  let p := integerNoise grid
  let E := accepted radius
  let P := sphereLaw κ grid_pos
  have e : P.toOuterMeasure (good κ) = (p.toOuterMeasure E)^Fintype.card κ := by
    have ep : p = gaussZ (width grid) (width_pos grid_pos) := by
      unfold p integerNoise
      dsimp only
      have hw := width_pos grid_pos
      unfold width at hw
      rw [dite_eq_left hw]
      rfl
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← Finset.card_univ,
      ← Finset.prod_const, prod_tsum (fun _ : κ => E.indicator (⇑p))]
    apply tsum_congr
    intro z
    by_cases h : z ∈ good κ
    · rw [Set.indicator_of_mem h]
      change (∏ i, gaussZ (width grid) (width_pos grid_pos) (z i)) = _
      exact Finset.prod_congr rfl fun i _ => by
        rw [Set.indicator_of_mem (show z i ∈ E from h i), ep]
    · rw [Set.indicator_of_notMem h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem (show z i ∉ E from hi) _)).symm
  have hl : 2 ≤ Real.sqrt (2*Real.pi) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have hu : Real.sqrt (2*Real.pi) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have ht : (p.toOuterMeasure Eᶜ).toReal ≤ 6*(1/4:ℝ)^64 :=
    CDT.tail_le grid radius 64 (by norm_num only [grid, Rat.cast_pow, Rat.cast_ofNat]; linarith)
      (by norm_num only [grid,radius, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; rw [show Real.sqrt 64 = 8 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]; linarith)
  have hr : (Fintype.card κ : ℝ) ≤ 2^24 := by exact_mod_cast hn
  have hb : 1 - 6*(1/4:ℝ)^64 ≤ (p.toOuterMeasure E).toReal := by
    linarith [PMF.toOuterMeasure_toReal_add_compl p E]
  have hf := pow_le_pow_left₀ (by norm_num) hb (Fintype.card κ)
  rw [sub_eq_add_neg] at hf
  have h := (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ -(6*(1/4)^64)) (Fintype.card κ)).trans hf
  have hs := PMF.toOuterMeasure_toReal_add_compl P (good κ)
  rw [e, ENNReal.toReal_pow] at hs
  rw [← ENNReal.toReal_le_toReal (PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
  change (P.toOuterMeasure (good κ)ᶜ).toReal ≤ _
  linarith

theorem bind_good {α β : Type} (p : PMF α) {f g : α → PMF β} {E : Set α} {δ : ℝ≥0∞}
    (h : ∀ x ∈ E, CloseTo (f x) (g x) δ) :
    CloseTo (p.bind f) (p.bind g) (δ + p.toOuterMeasure Eᶜ) := by
  intro F
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← add_assoc,
    PMF.toOuterMeasure_apply p]
  have e : δ = ∑' x, p x * δ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [e, ← tsum_add, ← tsum_add]
  apply tsum_le_tsum
  intro x
  dsimp only
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_notMem (show x ∉ Eᶜ from fun h => h hx), add_zero, ← mul_add]
    exact mul_le_mul_right (h x hx F) _
  · rw [Set.indicator_of_mem (show x ∈ Eᶜ from hx)]
    exact (mul_le_mul_right (PMF.toOuterMeasure_le_one _ _) _).trans (by rw [mul_one]; exact le_add_self)

variable {p : Params}

abbrev Seed (p : Params) := Fin (p.mB * p.n)
abbrev Transform (p : Params) := Matrix (Coordinate p) (Seed p) ℝ

def decoded (I : Input p) (P : Profile p) (z : Seed p → ℤ) (i : Coordinate p) :=
  (centers I P (fun j => (z j : ZMod (2*P.seedCut+1))) i : ℝ) / 2^bits P

def ErrorBound (a : Accuracy) (I : Input p) (P : Profile p) (C : Transform p) :=
  ∀ z ∈ good (Seed p), let e := decoded I P z - C *ᵥ realVec z
                      e ⬝ᵥ e ≤ 2*a.c^2

variable [NeZero p.q]

theorem seed_eq (I : Input p) (P : Profile p) (hg : P.grid = 48) :
    untruncated (scheme I P) = (sphereLaw (Seed p) grid_pos).bind fun z =>
      (rounding P.roundingPos (decoded I P z)).map projectCol := by
  let _ : NeZero (2*P.seedCut+1) := ⟨by omega⟩
  have e : (scheme I P).seedStd = grid := by simp [scheme, hg, grid]
  unfold untruncated perturb
  dsimp only
  rw [e]
  change (PMF.pi (fun _ : Seed p => noise (2*P.seedCut+1) grid)).bind
    (fun x => roundAll (centers I P x) (fun a => CDT.roundIdeal (width_pos P.roundingPos) a (bits P))) = _
  rw [← sphereLaw_mod grid_pos, PMF.bind_map]
  apply congrArg
  funext z
  exact (round_project P.roundingPos (centers I P (fun j => ↑(z j))) (bits P)).symm

theorem center_bound (a : Accuracy) (I : Input p) (P : Profile p) (C : Transform p) (hg : P.grid = 48)
    (hu : 16 ≤ variance P.roundingStd) (hn : p.mB*p.n ≤ 2^24) (h : ErrorBound a I P C) :
    CloseTo (untruncated (scheme I P)) ((linearLaw grid_pos P.roundingPos C).map projectCol)
      (ENNReal.ofReal (3*a.c/4) + ENNReal.ofReal (1/2^96)) := by
  rw [seed_eq I P hg, linearLaw, PMF.map_bind]
  apply CloseTo.mono _ (add_le_add le_rfl (seed_tail (κ := Seed p) (by simpa [Seed] using hn)))
  refine bind_good _ fun z hz => ?_
  exact (centers_tv a P.roundingPos hu (by simpa [Coordinate, Params.mB] using hn)
    _ _ (h z hz)).map projectCol

end
end AdvancedEncryption.ExpLUT.Practical.Stability

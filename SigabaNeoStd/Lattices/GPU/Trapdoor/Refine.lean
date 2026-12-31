import SigabaNeoStd.Lattices.GPU.Trapdoor.Refine.Rounding

/-!
# The interval used by the refinement of the CUDA perturbation test

`decide` in `cuda/perturb.cuh` compares a coin with `exp (-π δ)` for
`δ = 2^-80 vᵀ (I - H)⁻¹ v`, `H = 2^-36 XᵀX` and `v = 2^-scale Xᵀ p`. After `k`
refinements it holds

* `lo`, the Q32.224 floor of `d k = 2^-80 ∑ j ≤ k, v ⬝ᵥ w j`, where `w 0 = v` and
  `w (j+1) = ⌊2^208 (H (w j))⌋ / 2^208` in every coordinate,
* `tail`, obtained from the floor `lo₀` of `d 0 = 2^-80 ‖v‖²` by one upward contraction
  with `2 r` and `k` more with `r`, the largest absolute row sum of `H`.

It then uses the interval `[lo - 2^-216, lo + tail + 2^-216]`. `refine_interval` proves
that `δ` lies in it whenever `r ≤ 1/2`, the dimension is at most `2^16`, `d 0 ≤ 64` and
`k ≤ 224`. The slack pays for three losses:

* at most `2^-228` from the floors in `w`, since `‖v‖₁ ≤ 2^51`,
* less than `2^-224` from the floor in `lo`,
* at most `2^-224` because the kernel contracts `lo₀` and not `d 0`.

`refine_correction` restates the result for `MP12.correction` at the widths
`g = 2^(4+scale)` and `s = 2^18 g` of the sampler.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Matrix
open SigabaNeo.Lattices.Trapdoor

variable {n m : ℕ}

section Interval

variable {H : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} {v y : MP12.RV n} {w : ℕ → MP12.RV n}

private theorem drift (h : Contraction H r) (hn : n ≤ 2^16) (hd : MP12.sq v / 2^80 ≤ 64)
    (hw : Rounded H v (1/2^208) w) {k : ℕ} (hk : k ≤ 224) :
    |∑ j ∈ Finset.range (k+1), v ⬝ᵥ w j - ∑ j ∈ Finset.range (k+1), v ⬝ᵥ (H^j) *ᵥ v| / 2^80 ≤
      1/2^228 := by
  have hv : MP12.sq v ≤ 2^86 := by
    have t := (div_le_iff₀ (by positivity)).mp hd
    norm_num at t ⊢
    linarith
  have a := hw.sum_error h k
  have b := abs_sum_le hn hv
  have c : (k : ℝ) ≤ 224 := by exact_mod_cast hk
  have e : (k : ℝ) * ((∑ i, |v i|) * (2 * (1/2^208))) ≤ 224 * (2^51 * (2 * (1/2^208))) :=
    mul_le_mul c (mul_le_mul_of_nonneg_right b (by positivity))
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  refine a.trans (e.trans ?_)
  norm_num

/-- The partial sum of the kernel never falls below its first term by more than
`2^-228`. With an integer `Xᵀ p` and `scale < 74` the accumulator is thus nonnegative. -/
theorem partial_lower (h : Contraction H r) (hn : n ≤ 2^16) (hd : MP12.sq v / 2^80 ≤ 64)
    (hw : Rounded H v (1/2^208) w) {k : ℕ} (hk : k ≤ 224) :
    MP12.sq v / 2^80 - 1/2^228 ≤ (∑ j ∈ Finset.range (k+1), v ⬝ᵥ w j) / 2^80 := by
  have a := drift h hn hd hw hk
  have b := div_le_div_of_nonneg_right (h.first_le v k) (by positivity : (0:ℝ) ≤ 2^80)
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^80), ← abs_div, sub_div] at a
  linarith [(abs_le.mp a).1]

/-- The interval of `decide` contains `δ = 2^-80 v ⬝ᵥ y`, where `y` solves
`y - H y = v`. Here `lo` and `lo₀` are the truncated current and first partial sums. -/
theorem refine_interval (h : Contraction H r) (hy : y - H *ᵥ y = v) (hn : n ≤ 2^16)
    (hd : MP12.sq v / 2^80 ≤ 64) (hw : Rounded H v (1/2^208) w) {k : ℕ} (hk : k ≤ 224)
    {lo lo₀ tail : ℝ}
    (hlo : lo ≤ (∑ j ∈ Finset.range (k+1), v ⬝ᵥ w j) / 2^80)
    (hlo' : (∑ j ∈ Finset.range (k+1), v ⬝ᵥ w j) / 2^80 < lo + 1/2^224)
    (hlo₀ : MP12.sq v / 2^80 < lo₀ + 1/2^224)
    (htail : 2 * lo₀ * r^(k+1) ≤ tail) :
    lo - 1/2^216 ≤ (v ⬝ᵥ y) / 2^80 ∧ (v ⬝ᵥ y) / 2^80 ≤ lo + tail + 1/2^216 := by
  have a := drift h hn hd hw hk
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^80), ← abs_div, sub_div] at a
  obtain ⟨a1, a2⟩ := abs_le.mp a
  obtain ⟨s1, s2⟩ := h.series hy k
  have p : (0:ℝ) ≤ 2^80 := by positivity
  have s1' := div_le_div_of_nonneg_right s1 p
  have s2' := div_le_div_of_nonneg_right s2 p
  rw [sub_div] at s1' s2'
  rw [zero_div] at s1'
  have ρ0 : 0 ≤ r^(k+1) := pow_nonneg h.nonneg _
  have ρ1 : r^(k+1) ≤ 1/2 := by
    have a := pow_le_pow_left₀ h.nonneg h.half (k+1)
    have b : ((1:ℝ)/2)^(k+1) ≤ (1/2)^1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos k)
    rw [pow_one] at b
    linarith
  have t : 2 * r^(k+1) * MP12.sq v / 2^80 ≤ 2 * lo₀ * r^(k+1) + 1/2^224 := by
    have u := mul_le_mul_of_nonneg_left hlo₀.le ρ0
    have u' := mul_le_mul_of_nonneg_right ρ1 (by positivity : (0:ℝ) ≤ 1/2^224)
    have e : 2 * r^(k+1) * MP12.sq v / 2^80 = 2 * (r^(k+1) * (MP12.sq v / 2^80)) := by ring
    rw [e]
    linarith
  have c : (1:ℝ)/2^228 + 1/2^224 + 1/2^224 ≤ 1/2^216 := by norm_num
  constructor <;> linarith

end Interval

/-! ## The correction of the MP12 sampler -/

/-- `H = 2^-36 XᵀX`. -/
noncomputable def scaledGram (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1/2^36 : ℝ) • (Xᵀ * X)

/-- `v = 2^-scale Xᵀ p`. -/
noncomputable def scaledImage (X : Matrix (Fin m) (Fin n) ℝ) (scale : ℕ) (p : MP12.RV m) :
    MP12.RV n :=
  (1/2^scale : ℝ) • (Xᵀ *ᵥ p)

/-- The gadget width `g = 2^(4+scale)` of the kernel. -/
noncomputable def gadgetWidth (scale : ℕ) : ℝ := 2^(4+scale)

/-- The proposal width `s = 2^18 g` of the kernel. -/
noncomputable def proposalWidth (scale : ℕ) : ℝ := gadgetWidth scale * 2^18

variable (X : Matrix (Fin m) (Fin n) ℝ) (scale : ℕ)

theorem scaledGram_dot (x : MP12.RV n) :
    x ⬝ᵥ scaledGram X *ᵥ x = MP12.sq (X *ᵥ x) / 2^36 := by
  rw [scaledGram, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, MP12.adjoint_dot,
    ← MP12.sq_dot, smul_eq_mul]
  ring

/-- A bound `B ≤ 2^35` on the absolute row sums of `XᵀX` makes `H` a contraction. -/
theorem scaledGram_contraction {B : ℝ} (hB : ∀ i, ∑ j, |(Xᵀ * X) i j| ≤ B) (h0 : 0 ≤ B)
    (h1 : B ≤ 2^35) : Contraction (scaledGram X) (B / 2^36) where
  symm := by rw [scaledGram, transpose_smul, transpose_mul, transpose_transpose]
  psd x := by
    rw [scaledGram_dot]
    exact div_nonneg (MP12.sq_nonneg' _) (by positivity)
  rows i := by
    have e : ∑ j, |scaledGram X i j| = (∑ j, |(Xᵀ * X) i j|) / 2^36 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [scaledGram, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (hB i) (by positivity)
  nonneg := div_nonneg h0 (by positivity)
  half := by
    rw [div_le_iff₀ (by positivity)]
    norm_num at h1 ⊢
    linarith

theorem complement_eq :
    MP12.complement X (proposalWidth scale) (gadgetWidth scale) = 1 - scaledGram X := by
  have g : gadgetWidth scale ≠ 0 := by unfold gadgetWidth; positivity
  have e : gadgetWidth scale^2 / proposalWidth scale^2 = 1/2^36 := by
    unfold proposalWidth
    field_simp
  rw [MP12.complement, e, scaledGram]

variable {X}

/-- The row bound implies the quantitative gap required by the MP12 analysis. -/
theorem gap {r : ℝ} (h : Contraction (scaledGram X) r) :
    MP12.Gap X (proposalWidth scale) (gadgetWidth scale) := by
  have g : (16 : ℝ) ≤ gadgetWidth scale := by
    unfold gadgetWidth
    rw [pow_add]
    have t : (1 : ℝ) ≤ 2^scale := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨?_, g, fun z ↦ ?_⟩
  · unfold proposalWidth
    linarith
  · have t := h.dot_le z z
    rw [scaledGram_dot] at t
    have q := mul_nonneg (sub_nonneg.mpr h.half) (MP12.sq_nonneg' z)
    have u : MP12.sq (X *ᵥ z) ≤ 2^35 * MP12.sq z := by
      have t' := (div_le_iff₀ (by positivity)).mp (t.trans (by linarith :
        r * (MP12.sq z + MP12.sq z) / 2 ≤ MP12.sq z / 2))
      norm_num at t' ⊢
      linarith
    have w := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2 * gadgetWidth scale^2)
    unfold proposalWidth
    calc 2 * gadgetWidth scale^2 * MP12.sq (X *ᵥ z)
        ≤ 2 * gadgetWidth scale^2 * (2^35 * MP12.sq z) := w
      _ = (gadgetWidth scale * 2^18)^2 * MP12.sq z := by ring

variable (X)

/-- The correction of the MP12 analysis is the quantity `δ` of the kernel. -/
theorem correction_eq (p : MP12.RV m) :
    MP12.correction X (proposalWidth scale) (gadgetWidth scale) p =
      (scaledImage X scale p ⬝ᵥ
        (MP12.complement X (proposalWidth scale) (gadgetWidth scale))⁻¹ *ᵥ
          scaledImage X scale p) / 2^80 := by
  have e : Xᵀ *ᵥ p = (2^scale : ℝ) • scaledImage X scale p := by
    rw [scaledImage, smul_smul]
    field_simp
    rw [one_smul]
  rw [MP12.correction, e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]
  unfold proposalWidth gadgetWidth
  rw [pow_add]
  have t : (2:ℝ)^scale ≠ 0 := by positivity
  field_simp

variable {X}

/-- The interval of `decide` contains the MP12 correction. The row bound `B` is the
integer `Key::row_bound`, so that `r = B / 2^36`. -/
theorem refine_correction {B : ℝ} (hB : ∀ i, ∑ j, |(Xᵀ * X) i j| ≤ B) (h0 : 0 ≤ B)
    (h1 : B ≤ 2^35) (hn : n ≤ 2^16) (p : MP12.RV m)
    (hd : MP12.sq (scaledImage X scale p) / 2^80 ≤ 64) {w : ℕ → MP12.RV n}
    (hw : Rounded (scaledGram X) (scaledImage X scale p) (1/2^208) w) {k : ℕ} (hk : k ≤ 224)
    {lo lo₀ tail : ℝ}
    (hlo : lo ≤ (∑ j ∈ Finset.range (k+1), scaledImage X scale p ⬝ᵥ w j) / 2^80)
    (hlo' : (∑ j ∈ Finset.range (k+1), scaledImage X scale p ⬝ᵥ w j) / 2^80 < lo + 1/2^224)
    (hlo₀ : MP12.sq (scaledImage X scale p) / 2^80 < lo₀ + 1/2^224)
    (htail : 2 * lo₀ * (B / 2^36)^(k+1) ≤ tail) :
    lo - 1/2^216 ≤ MP12.correction X (proposalWidth scale) (gadgetWidth scale) p ∧
      MP12.correction X (proposalWidth scale) (gadgetWidth scale) p ≤ lo + tail + 1/2^216 := by
  have h := scaledGram_contraction X hB h0 h1
  have hy := (gap scale h).inverse_apply (scaledImage X scale p)
  rw [complement_eq, sub_mulVec, one_mulVec, ← complement_eq X scale] at hy
  rw [correction_eq]
  exact refine_interval h hy hn hd hw hk hlo hlo' hlo₀ htail

/-- The same statement for the words of the kernel: `lo` and `lo₀` are Q32.224 floors and
the tail word follows `contract`. -/
theorem refine_words {R : ℕ} (hB : ∀ i, ∑ j, |(Xᵀ * X) i j| ≤ R) (h1 : R ≤ 2^35)
    (hn : n ≤ 2^16) (p : MP12.RV m)
    (hd : MP12.sq (scaledImage X scale p) / 2^80 ≤ 64) {k : ℕ} (hk : k ≤ 224) {lo lo₀ : ℕ}
    (hlo : (lo : ℝ) = ⌊(∑ j ∈ Finset.range (k+1), scaledImage X scale p ⬝ᵥ
      floorIterates (scaledGram X) (scaledImage X scale p) (2^208) j) / 2^80 * 2^224⌋)
    (hlo₀ : (lo₀ : ℝ) = ⌊MP12.sq (scaledImage X scale p) / 2^80 * 2^224⌋) :
    (lo : ℝ) / 2^224 - 1/2^216 ≤
        MP12.correction X (proposalWidth scale) (gadgetWidth scale) p ∧
      MP12.correction X (proposalWidth scale) (gadgetWidth scale) p ≤
        (lo : ℝ) / 2^224 + (tailWord lo₀ R k : ℝ) / 2^224 + 1/2^216 := by
  have P : (0:ℝ) < 2^224 := by positivity
  have hw := floorIterates_rounded (scaledGram X) (scaledImage X scale p)
    (by positivity : (0:ℝ) < 2^208)
  refine refine_correction scale hB (Nat.cast_nonneg R) (by exact_mod_cast h1) hn p hd hw hk
    (lo₀ := lo₀ / 2^224) ?_ ?_ ?_ (tailWord_real lo₀ R k)
  · rw [div_le_iff₀ P, hlo]
    exact Int.floor_le _
  · rw [← add_div, lt_div_iff₀ P, hlo]
    exact Int.lt_floor_add_one _
  · rw [← add_div, lt_div_iff₀ P, hlo₀]
    exact Int.lt_floor_add_one _

end SigabaNeo.Lattices.GPU.Trapdoor

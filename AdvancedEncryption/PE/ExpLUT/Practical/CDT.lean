import PE.ExpLUT.Practical.SamplerError

/-!
Integer cumulative distribution tables on a bounded interval. The table
compiler is a specification using exact real probabilities. Lookup only
compares integers. A separate bound accepts tables with inexact thresholds.
The width of a shifted Gaussian is in lattice units.
-/
namespace AdvancedEncryption.ExpLUT.Practical.CDT

open SigabaNeo.Lattices Cslib.Probability SamplerError MeasureTheory ZLattice
open scoped ENNReal

/-- Exclusive lower endpoints. Only entries from `b-c` to `b+c+1` are read. -/
structure Table (b : ℤ) (c k : ℕ) where
  cut : ℤ → ℕ
  mono : Monotone cut
  lo : cut (b - c) = 0
  hi : cut (b + c + 1) = 2 ^ k

variable {b : ℤ} {c k : ℕ}

namespace Table

def hits (t : Table b c k) (u : Fin (2 ^ k)) : Finset ℤ :=
  (Finset.Icc (b - c) (b + c)).filter fun z => u.val < t.cut (z + 1)

theorem hits_nonempty (t : Table b c k) (u : Fin (2 ^ k)) : (t.hits u).Nonempty := by
  refine ⟨b + c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
  rw [t.hi]
  exact u.isLt

/-- First strict upper threshold. Duplicate thresholds give empty bins. -/
def lookup (t : Table b c k) (u : Fin (2 ^ k)) : ℤ :=
  (t.hits u).min' (t.hits_nonempty u)

theorem lookup_iff (t : Table b c k) (u : Fin (2 ^ k)) (z : ℤ)
    (hz : z ∈ Finset.Icc (b - c) (b + c)) :
    t.lookup u = z ↔ t.cut z ≤ u.val ∧ u.val < t.cut (z + 1) := by
  have hm : t.lookup u ∈ t.hits u := Finset.min'_mem _ _
  obtain ⟨_, hu⟩ := Finset.mem_filter.mp hm
  constructor
  · rintro rfl
    refine ⟨?_, hu⟩
    by_contra! h
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hz
    by_cases h0 : t.lookup u = b - c
    · rw [h0, t.lo] at h
      omega
    have hprev : t.lookup u - 1 ∈ t.hits u := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rwa [sub_add_cancel]
    have : t.lookup u ≤ t.lookup u - 1 := Finset.min'_le _ _ hprev
    omega
  · rintro ⟨hl, hr⟩
    have hle : t.lookup u ≤ z := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hz, hr⟩)
    refine le_antisymm hle ?_
    by_contra! h
    exact (not_lt_of_ge ((t.mono (show t.lookup u + 1 ≤ z by omega)).trans hl)) hu

noncomputable def draw (t : Table b c k) : PMF ℤ :=
  (PMF.uniformOfFintype (Fin (2 ^ k))).map t.lookup

theorem draw_apply (t : Table b c k) (z : ℤ) (hz : z ∈ Finset.Icc (b - c) (b + c)) :
    t.draw z = ((t.cut (z + 1) - t.cut z : ℕ) : ℝ≥0∞) / ↑(2 ^ k : ℕ) := by
  have hcard : (Finset.univ.filter fun u : Fin (2 ^ k) => z = t.lookup u).card =
      (Finset.Ico (t.cut z) (t.cut (z + 1))).card := by
    refine Finset.card_bij (fun u _ => u.val) (fun u hu => ?_)
      (fun _ _ _ _ he => Fin.ext he) (fun i hi => ?_)
    · exact Finset.mem_Ico.mpr ((t.lookup_iff u z hz).mp (Finset.mem_filter.mp hu).2.symm)
    · have hmax := t.mono (show z + 1 ≤ b + c + 1 by
        have := Finset.mem_Icc.mp hz
        omega)
      rw [t.hi] at hmax
      let u : Fin (2 ^ k) := ⟨i, lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hmax⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((t.lookup_iff u z hz).mpr (Finset.mem_Ico.mp hi)).symm⟩, rfl⟩
  rw [draw, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, Nat.card_Ico, div_eq_mul_inv]

end Table

noncomputable section

/-- Mass strictly below z, in units of one uniform word. -/
def count (μ : PMF ℤ) (k : ℕ) (z : ℤ) : ℝ :=
  (μ.toOuterMeasure (Set.Iio z)).toReal * ↑(2 ^ k : ℕ)

theorem count_mono (μ : PMF ℤ) (k : ℕ) : Monotone (count μ k) := by
  intro x y h
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (μ.toOuterMeasure.mono (Set.Iio_subset_Iio h))) (by positivity)

theorem count_succ (μ : PMF ℤ) (k : ℕ) (z : ℤ) :
    count μ k (z + 1) = count μ k z + (μ z).toReal * ↑(2 ^ k : ℕ) := by
  have h : μ.toOuterMeasure (Set.Iio (z + 1)) =
      μ.toOuterMeasure (Set.Iio z) + μ z := by
    rw [show Set.Iio (z + 1) = Set.Iio z ∪ {z} by
      ext x
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
      omega, ← μ.toOuterMeasure_apply_singleton z,
      ← μ.toMeasure_apply_eq_toOuterMeasure_apply (by measurability),
      ← μ.toMeasure_apply_eq_toOuterMeasure_apply (measurableSet_Iio),
      ← μ.toMeasure_apply_eq_toOuterMeasure_apply (measurableSet_singleton z)]
    exact measure_union (by simp) (measurableSet_singleton _)
  unfold count
  rw [h, ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.apply_ne_top _ _), add_mul]

/-- Canonical floor table for an already truncated PMF. -/
def compile (μ : PMF ℤ) (h : μ.support ⊆ Set.Icc (b - c) (b + c)) (k : ℕ) : Table b c k where
  cut z := ⌊count μ k z⌋₊
  mono := Nat.floor_mono.comp (count_mono μ k)
  lo := by
    have h0 : μ.toOuterMeasure (Set.Iio (b - c)) = 0 :=
      (μ.toOuterMeasure_apply_eq_zero_iff _).mpr
        (Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge (h hx).1 hy)
    simp [count, h0]
  hi := by
    have h1 : μ.toOuterMeasure (Set.Iio (b + c + 1)) = 1 := by
      rw [μ.toOuterMeasure_apply_eq_one_iff]
      intro x hx
      exact lt_of_le_of_lt (h hx).2 (by omega)
    unfold count
    rw [h1, ENNReal.toReal_one, one_mul, Nat.floor_natCast]

/-- Per-table loss for a maximum deficit d in each bin, in counts. -/
def loss (c k : ℕ) (d : ℝ) := (2 * (c : ℝ) + 1) * (d / ↑(2 ^ k : ℕ))

/-- Applies also to integer-generated tables, given bounds on bin widths. -/
theorem table_tv (μ : PMF ℤ) (h : μ.support ⊆ Set.Icc (b - c) (b + c)) (t : Table b c k)
    {d : ℝ}
    (err : ∀ z ∈ Finset.Icc (b - c) (b + c),
      (μ z).toReal * ↑(2 ^ k : ℕ) ≤ (t.cut (z + 1) : ℝ) - t.cut z + d) :
    CloseTo t.draw μ (ENNReal.ofReal (loss c k d)) := by
  apply CloseTo.symm
  rw [closeTo_iff_tsum_tsub_le]
  have hz : ∀ z ∉ Finset.Icc (b - c) (b + c), μ z - t.draw z = 0 := by
    intro z hn
    have h0 : μ z = 0 := by
      by_contra he
      exact hn (Finset.mem_Icc.mpr (h (PMF.mem_support_iff _ _ |>.mpr he)))
    simp [h0]
  rw [tsum_eq_sum hz]
  have hN : (0 : ℝ) < ↑(2 ^ k : ℕ) := by positivity
  refine (Finset.sum_le_sum (s := Finset.Icc (b - c) (b + c))
    (g := fun _ => ENNReal.ofReal (d / ↑(2 ^ k : ℕ))) ?_).trans ?_
  · intro z hin
    have hr : (μ z).toReal - (t.draw z).toReal ≤ d / ↑(2 ^ k : ℕ) := by
      rw [t.draw_apply z hin, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, Nat.cast_sub (t.mono (show z ≤ z + 1 by omega)),
        sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]
      linarith [err z hin]
    have ht := ENNReal.ofReal_le_ofReal hr
    rwa [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top z),
      ENNReal.ofReal_toReal (t.draw.apply_ne_top z)] at ht
  · rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc,
      show (b + c + 1 - (b - c)).toNat = 2 * c + 1 by omega, loss,
      ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp

def quant (c k : ℕ) : ℝ := loss c k 1

theorem quant_nonneg (c k : ℕ) : 0 ≤ quant c k := by
  unfold quant loss
  positivity

/-- One-sided discrepancies suffice since both laws have mass one. -/
theorem compile_tv (μ : PMF ℤ) (h : μ.support ⊆ Set.Icc (b - c) (b + c)) (k : ℕ) :
    CloseTo (compile μ h k).draw μ (ENNReal.ofReal (quant c k)) := by
  apply table_tv μ h _ (d := 1)
  intro z _
  have h0 : 0 ≤ count μ k z := by unfold count; positivity
  have hs := Nat.lt_floor_add_one (count μ k (z + 1))
  dsimp only [compile]
  linarith [Nat.floor_le h0, count_succ μ k z]

private theorem filtered_support (μ : PMF ℤ) (s : Set ℤ) (hs : ∃ x ∈ s, x ∈ μ.support)
    (h : s ⊆ Set.Icc (b - c) (b + c)) : (μ.filter s hs).support ⊆ Set.Icc (b - c) (b + c) :=
  fun _ hx => h ((PMF.mem_support_filter_iff hs).mp hx).1

private theorem box (σ : ℚ) (c : ℕ) :
    ((integerNoise σ).filter (accepted c) (accepts_zero σ c)).support ⊆
      Set.Icc (0 - (c : ℤ)) (0 + (c : ℤ)) := by
  apply filtered_support
  intro z hz
  change z.natAbs ≤ c at hz
  rw [Set.mem_Icc]
  omega

def centered (m : ℕ) (σ : ℚ) (c k : ℕ) : PMF (ZMod m) :=
  (compile _ (box σ c) k).draw.map fun z : ℤ => (z : ZMod m)

theorem centered_tv (m : ℕ) (σ : ℚ) (c k : ℕ) :
    CloseTo (centered m σ c k) (noise m σ) (ENNReal.ofReal (quant c k + tail σ c)) :=
  sampler_tv m σ c _ (quant_nonneg c k)
    ((compile_tv _ (box σ c) k).map fun z : ℤ => (z : ZMod m))

theorem tail_le (σ : ℚ) (c M : ℕ) (hw : 1 ≤ Real.sqrt (2 * Real.pi) * σ)
    (hc : Real.sqrt (2 * Real.pi) * σ * Real.sqrt M ≤ c) :
    tail σ c ≤ 6 * (1 / 4 : ℝ) ^ M := by
  have hs : 0 < Real.sqrt (2 * Real.pi) * σ := by linarith
  unfold tail integerNoise
  dsimp only
  rw [dite_eq_left hs]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (le_trans (measure_mono ?_) (gaussZ_tail hw hs M))).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
  intro z hz
  change ¬ z.natAbs ≤ c at hz
  change _ ≤ |(z : ℝ)|
  refine hc.trans ?_
  exact_mod_cast (show (c : ℤ) ≤ |z| by rw [← Int.natCast_natAbs]; omega)

/-- Gaussian rounding with fixed-point center a / 2^f. -/
def center (a : ℤ) (f : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ => (a : ℝ) / 2 ^ f

def roundIdeal {s : ℝ} (hs : 0 < s) (a : ℤ) (f : ℕ) : PMF ℤ :=
  PMF.map (fun z : perp B0 => toInt (z : EuclideanSpace ℝ (Fin 1)) 0)
    (discreteGaussian (perp B0) s hs (center a f))

def window (a : ℤ) (f c : ℕ) : Set ℤ :=
  Set.Icc (⌊(a : ℝ) / 2 ^ f⌋ - c) (⌊(a : ℝ) / 2 ^ f⌋ + c)

theorem round_accepts {s : ℝ} (hs : 0 < s) (a : ℤ) (f c : ℕ) :
    ∃ x ∈ window a f c, x ∈ (roundIdeal hs a f).support := by
  let x := ⌊(a : ℝ) / 2 ^ f⌋
  refine ⟨x, Set.mem_Icc.mpr ⟨by omega, by omega⟩, (PMF.mem_support_map_iff _ _ _).mpr ?_⟩
  exact ⟨ptZ x, by simp, toInt_ptZ x⟩

def roundDraw {s : ℝ} (hs : 0 < s) (a : ℤ) (f c k : ℕ) : PMF ℤ :=
  (compile _ (filtered_support _ _ (round_accepts hs a f c) (Set.Subset.refl _ :
    window a f c ⊆ Set.Icc (⌊(a : ℝ) / 2 ^ f⌋ - c) (⌊(a : ℝ) / 2 ^ f⌋ + c))) k).draw

theorem round_tail {s : ℝ} (hs : 0 < s) (a : ℤ) (f c M : ℕ)
    (hw : 1 ≤ s) (hc : s * Real.sqrt M ≤ c) :
    (roundIdeal hs a f).toOuterMeasure (window a f c)ᶜ ≤ ENNReal.ofReal (6 * (1 / 4 : ℝ)^M) := by
  have hnum : ENNReal.ofReal (3 * 2 ^ 1 * (1 / 4) ^ M) = ENNReal.ofReal (6 * (1 / 4) ^ M) := by
    congr 1; ring
  rw [roundIdeal, PMF.toOuterMeasure_map_apply, ← hnum]
  refine le_trans (measure_mono ?_) (gauss_tail_gen B0 hs (dualMassE_B0 hw) (center a f) M)
  intro z hz
  obtain ⟨y, -, hy⟩ := Submodule.mem_map.mp z.2
  simp only [Set.mem_preimage, Set.mem_compl_iff, window, Set.mem_Icc, ← hy, toInt_embed] at hz
  simp only [Set.mem_ofPred_eq, ← hy, EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply,
    Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  refine hc.trans ?_
  change (c : ℝ) ≤ |(y 0 : ℝ) - (a : ℝ) / 2 ^ f|
  by_cases hl : y 0 < ⌊(a : ℝ) / 2 ^ f⌋ - c
  · have h : (y 0 : ℝ) < ↑⌊(a : ℝ) / 2 ^ f⌋ - c := by exact_mod_cast hl
    linarith [Int.floor_le ((a : ℝ) / 2 ^ f), neg_le_abs ((y 0 : ℝ) - a / 2 ^ f)]
  · have h : (↑⌊(a : ℝ) / 2 ^ f⌋ : ℝ) + c + 1 ≤ (y 0 : ℝ) := by
      exact_mod_cast (show ⌊(a : ℝ) / 2 ^ f⌋ + c + 1 ≤ y 0 by omega)
    linarith [Int.lt_floor_add_one ((a : ℝ) / 2 ^ f), le_abs_self ((y 0 : ℝ) - a / 2 ^ f)]

theorem round_tv {s : ℝ} (hs : 0 < s) (a : ℤ) (f c k M : ℕ)
    (hw : 1 ≤ s) (hc : s * Real.sqrt M ≤ c) :
    CloseTo (roundDraw hs a f c k) (roundIdeal hs a f)
      (ENNReal.ofReal (quant c k + 6 * (1 / 4 : ℝ)^M)) := by
  rw [ENNReal.ofReal_add (quant_nonneg c k) (by positivity)]
  unfold roundDraw
  exact (compile_tv _ _ _).trans
    ((rejection_tv _ _ (round_accepts hs a f c)).mono (round_tail hs a f c M hw hc))

end

/-! ### Scaling a uniform word into an integer total

`ranked` describes the strict rank test used by the CUDA CDT. For an
even number of bins one may pad by a final zero mass. The label map
permits scanning the bins in a different order from their outputs.
-/

structure Weights (b : ℤ) (c : ℕ) where
  w : ℤ → ℕ
  pos : 0 < ∑ z ∈ Finset.Icc (b - c) (b + c), w z

namespace Weights
variable (w : Weights b c)

def total := ∑ z ∈ Finset.Icc (b - c) (b + c), w.w z

def cumulative (z : ℤ) :=
  ∑ x ∈ Finset.Icc (b - c) (b + c), if x < z then w.w x else 0

theorem cumulative_succ (z : ℤ) (hz : z ∈ Finset.Icc (b - c) (b + c)) :
    w.cumulative (z + 1) = w.cumulative z + w.w z := by
  have he (x : ℤ) : (if x < z + 1 then w.w x else 0) =
      (if x < z then w.w x else 0) + (if x = z then w.w x else 0) := by
    split_ifs <;> omega
  simp only [cumulative, he, Finset.sum_add_distrib, Finset.sum_ite_eq', hz, ite_true]

noncomputable def ranked (k : ℕ) : Table b c k where
  cut z := ⌈(w.cumulative z : ℝ) * ↑(2 ^ k : ℕ) / w.total⌉₊
  mono := by
    intro i j hij
    apply Nat.ceil_mono
    have h : w.cumulative i ≤ w.cumulative j := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs <;> omega
    gcongr
  lo := by
    have h : w.cumulative (b - c) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      exact ite_eq_right (not_lt.mpr (Finset.mem_Icc.mp hz).1)
    simp [h]
  hi := by
    have h : w.cumulative (b + c + 1) = w.total := by
      apply Finset.sum_congr rfl
      intro z hz
      exact ite_eq_left (lt_of_le_of_lt (Finset.mem_Icc.mp hz).2 (by omega))
    have ht : 0 < (w.total : ℝ) := by exact_mod_cast (w.pos : 0 < w.total)
    rw [h, mul_div_cancel_left₀ _ ht.ne', Nat.ceil_natCast]

/-- Equivalence to testing floor(u * total / 2^k) against cumulative mass. -/
theorem rank_lt (k : ℕ) (u : Fin (2 ^ k)) (z : ℤ) :
    u.val < (w.ranked k).cut z ↔ u.val * w.total / 2 ^ k < w.cumulative z := by
  have ht : 0 < (w.total : ℝ) := by exact_mod_cast (w.pos : 0 < w.total)
  simp only [ranked, Nat.lt_ceil, lt_div_iff₀ ht, Nat.div_lt_iff_lt_mul
    (show 0 < 2 ^ k by positivity)]
  norm_cast

theorem lookup_rank (k : ℕ) (u : Fin (2 ^ k)) (z : ℤ)
    (hz : z ∈ Finset.Icc (b - c) (b + c)) :
    (w.ranked k).lookup u = z ↔
      w.cumulative z ≤ u.val * w.total / 2 ^ k ∧
      u.val * w.total / 2 ^ k < w.cumulative (z + 1) := by
  rw [Table.lookup_iff _ _ _ hz, ← not_lt, rank_lt, rank_lt, not_lt]

theorem draw_le (k : ℕ) (z : ℤ) (hz : z ∈ Finset.Icc (b - c) (b + c)) :
    ((w.ranked k).draw z).toReal ≤ (w.w z : ℝ) / w.total + 1 / ↑(2 ^ k : ℕ) := by
  have hn : (0 : ℝ) < ↑(2 ^ k : ℕ) := by positivity
  rw [Table.draw_apply _ _ hz, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Nat.cast_sub ((w.ranked k).mono (show z ≤ z + 1 by omega)),
    div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  let r (z : ℤ) := (w.cumulative z : ℝ) * ↑(2 ^ k : ℕ) / w.total
  have hhi : ((w.ranked k).cut (z + 1) : ℝ) < r (z + 1) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlo : r z ≤ ((w.ranked k).cut z : ℝ) := Nat.le_ceil _
  have he : r (z + 1) = r z + (w.w z : ℝ) / w.total * ↑(2 ^ k : ℕ) := by
    unfold r
    rw [w.cumulative_succ z hz, Nat.cast_add]
    ring
  linarith

/-- A one-sided bound on each integer weight in the original (unnormalized)
units suffices. The observed integer total automatically accounts for any
missing mass, including underestimation, zero weights and tail truncation. -/
theorem ranked_tv (k : ℕ) (label : ℤ → ℤ)
    (hinj : Set.InjOn label (Set.Icc (b - c) (b + c))) (μ : PMF ℤ)
    {Z δ : ℝ} (hZ : 0 ≤ Z) (hδ : 0 ≤ δ)
    (err : ∀ z ∈ Finset.Icc (b - c) (b + c), (w.w z : ℝ) ≤ (μ (label z)).toReal * Z + δ) :
    CloseTo ((w.ranked k).draw.map label) μ
      (ENNReal.ofReal ((2 * (c : ℝ) + 1) * (δ / w.total + 1 / ↑(2 ^ k : ℕ)) +
        max 0 (Z / w.total - 1))) := by
  classical
  let bins := Finset.Icc (b - c) (b + c)
  let t := w.ranked k
  have ht : 0 < (w.total : ℝ) := by exact_mod_cast (w.pos : 0 < w.total)
  let e := δ / w.total + 1 / (↑(2 ^ k : ℕ) : ℝ)
  have he : 0 ≤ e := by unfold e; positivity
  intro E
  let B := bins.filter fun z => label z ∈ E
  have hm : t.draw.toOuterMeasure (label ⁻¹' E) = ∑ z ∈ B, t.draw z := by
    rw [PMF.toOuterMeasure_apply]
    rw [tsum_eq_sum (s := B) ?_]
    · exact Finset.sum_congr rfl fun z hz =>
        Set.indicator_of_mem (show z ∈ label ⁻¹' E from (Finset.mem_filter.mp hz).2) _
    · intro z hz
      by_cases h : label z ∈ E
      · rw [Set.indicator_of_mem (show z ∈ label ⁻¹' E from h)]
        by_contra hn
        have hs : z ∈ t.draw.support := (PMF.mem_support_iff _ _).mpr hn
        obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
        have hu : t.lookup u ∈ t.hits u := Finset.min'_mem _ _
        exact hz (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, h⟩)
      · exact Set.indicator_of_notMem (show z ∉ label ⁻¹' E from h) _
  have hs : ∑ z ∈ B, (μ (label z)).toReal ≤ (μ.toOuterMeasure E).toReal := by
    have hi : Set.InjOn label (↑B : Set ℤ) := by
      apply hinj.mono
      exact fun _ hz => Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
    rw [← Finset.sum_image hi (f := fun x => (μ x).toReal),
      ← ENNReal.toReal_sum (fun x _ => μ.apply_ne_top x)]
    apply ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    rw [PMF.toOuterMeasure_apply]
    refine le_trans ?_ (sum_le_tsum (B.image label))
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact le_of_eq (Set.indicator_of_mem (Finset.mem_filter.mp hz).2 _).symm
  have hcard : (B.card : ℝ) ≤ 2 * (c : ℝ) + 1 := by
    have h : B.card ≤ bins.card := Finset.card_le_card (Finset.filter_subset _ _)
    unfold bins at h
    rw [Int.card_Icc, show (b + c + 1 - (b - c)).toNat = 2 * c + 1 by omega] at h
    exact_mod_cast h
  rw [PMF.toOuterMeasure_map_apply, ← ENNReal.toReal_le_toReal
      (PMF.toOuterMeasure_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), hm,
    ENNReal.toReal_sum (fun z _ => t.draw.apply_ne_top z)]
  calc
    _ ≤ ∑ z ∈ B, ((μ (label z)).toReal * (Z / w.total) + e) := by
      refine Finset.sum_le_sum fun z hz => (w.draw_le k z (Finset.mem_filter.mp hz).1).trans ?_
      have h := div_le_div_of_nonneg_right (err z (Finset.mem_filter.mp hz).1) ht.le
      unfold e
      rw [add_div, mul_div_assoc] at h
      linarith
    _ ≤ (μ.toOuterMeasure E).toReal * (Z / w.total) + (2 * c + 1) * e := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hs (by positivity))
        (mul_le_mul_of_nonneg_right hcard he)
    _ ≤ _ := by
      have hp : (μ.toOuterMeasure E).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one μ E)
      have h := mul_le_mul_of_nonneg_left (le_max_right 0 (Z / w.total - 1))
        (show 0 ≤ (μ.toOuterMeasure E).toReal from ENNReal.toReal_nonneg)
      have h' := mul_le_of_le_one_left (show 0 ≤ max 0 (Z / w.total - 1) from le_max_left _ _) hp
      dsimp only [e] at *
      linarith

/-- Integer binary search with an explicit iteration budget. The initial
upper bound is one past the last bin. -/
def search (r : ℕ) : ℕ → ℤ → ℤ → ℤ
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if lo < hi then
      let m := (lo + hi) / 2
      if r < w.cumulative (m + 1) then search r n lo m
      else search r n (m + 1) hi
    else lo

def findBin (k : ℕ) (u : Fin (2 ^ k)) :=
  w.search (u.val * w.total / 2 ^ k) (2 * c + 1) (b - c) (b + c + 1)

theorem findBin_eq (k : ℕ) (u : Fin (2 ^ k)) :
    w.findBin k u = (w.ranked k).lookup u := by
  let t := w.ranked k
  let j := t.lookup u
  let r := u.val * w.total / 2 ^ k
  have hm : j ∈ t.hits u := Finset.min'_mem _ _
  have hj := (Finset.mem_filter.mp hm).1
  obtain ⟨hl, hr⟩ := (w.lookup_rank k u j hj).mp rfl
  have hmono : Monotone w.cumulative := by
    intro x y h
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> omega
  have hs (n : ℕ) (lo hi : ℤ) (hlo : lo ≤ j) (hhi : j ≤ hi) (hn : hi - lo ≤ n) :
      w.search r n lo hi = j := by
    induction n generalizing lo hi with
    | zero => rw [search]; omega
    | succ n ih =>
      rw [search]
      split
      · dsimp only
        split
        · rename_i hlt
          have h : j < (lo + hi) / 2 + 1 :=
            lt_of_not_ge (fun h => (not_lt.mpr ((hmono h).trans hl)) hlt)
          apply ih <;> omega
        · rename_i hle
          have h : (lo + hi) / 2 + 1 < j + 1 :=
            lt_of_not_ge (fun h => hle (hr.trans_le (hmono h)))
          apply ih <;> omega
      · omega
  obtain ⟨hx, hy⟩ := Finset.mem_Icc.mp hj
  exact hs _ _ _ hx (by omega) (by omega)

noncomputable def binaryDraw (k : ℕ) : PMF ℤ :=
  (PMF.uniformOfFintype (Fin (2 ^ k))).map (w.findBin k)

/-- Output order for unit-step tables, alternating around the floor of
the center. A trailing zero bin may be added without changing any draw. -/
def alternate (base i : ℤ) : ℤ := if i % 2 = 0 then base - i / 2 else base + 1 + i / 2

theorem alternate_inj (base : ℤ) (c : ℕ) :
    Set.InjOn (alternate base) (Set.Icc ((c : ℤ) - c) ((c : ℤ) + c)) := by
  intro x hx y hy h
  rw [Set.mem_Icc] at hx hy
  unfold alternate at h
  split_ifs at h <;> omega

end Weights

/-- Pointwise formula used to compare raw integer weights at shifted centers. -/
theorem roundIdeal_apply {s : ℝ} (hs : 0 < s) (a : ℤ) (f : ℕ) (z : ℤ) :
    (roundIdeal hs a f z).toReal =
      Real.exp (-Real.pi * ((z : ℝ) - a / 2 ^ f)^2 / s^2) /
        gaussianMass (perp B0) s (center a f) := by
  rw [roundIdeal, PMF.map_apply, tsum_eq_single (ptZ z)]
  · rw [ite_eq_left (toInt_ptZ z).symm, discreteGaussian_apply_toReal]
    simp only [ProbabilityTheory.gaussianWeight, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      PiLp.sub_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, sq_abs]
    rfl
  · intro y hy
    exact ite_eq_right (fun h => hy ((eq_ptZ y).trans (congrArg ptZ h.symm)))

/-- Unit-step integer sampler. The mass error assumption is one-sided
and measured in integer units. The normalizer term accounts for both
truncation and any downward bias, using the actual computed total. -/
theorem binary_round_tv {s : ℝ} (hs : 0 < s) (a : ℤ) (f k : ℕ) (w : Weights (c : ℤ) c)
    {scale δ : ℝ} (hscale : 0 ≤ scale) (hδ : 0 ≤ δ)
    (err : ∀ i ∈ Finset.Icc ((c : ℤ) - c) ((c : ℤ) + c),
      let z := Weights.alternate ⌊(a : ℝ) / 2 ^ f⌋ i
      (w.w i : ℝ) ≤ Real.exp (-Real.pi * ((z : ℝ) - a / 2 ^ f)^2 / s^2) * scale + δ) :
    CloseTo ((w.binaryDraw k).map (Weights.alternate ⌊(a : ℝ) / 2 ^ f⌋))
      (roundIdeal hs a f)
      (ENNReal.ofReal ((2 * (c : ℝ) + 1) * (δ / w.total + 1 / ↑(2 ^ k : ℕ)) +
        max 0 (gaussianMass (perp B0) s (center a f) * scale / w.total - 1))) := by
  have hg := gaussianMass_pos (perp B0) s hs (center a f)
  rw [Weights.binaryDraw, funext (w.findBin_eq k)]
  refine w.ranked_tv k _ (Weights.alternate_inj _ _) _
    (mul_nonneg hg.le hscale) hδ ?_
  intro z hz
  rw [roundIdeal_apply, ← mul_assoc, div_mul_cancel₀ _ hg.ne']
  exact err z hz

end AdvancedEncryption.ExpLUT.Practical.CDT

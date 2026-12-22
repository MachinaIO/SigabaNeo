import PE.ExpLUT.Practical.Reliability.Narrow

/-! Fresh errors at the actual width 3.19. Inclusive cutoffs 27 and 31
correspond to exact rank prefixes ending just before bins 55 and 63.
The original random-word law and the fixed-slot decoder are both covered. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open BlockSampler.IntegerTable

def chi : ℚ := 319/100

def raw : Parameters := ⟨0,58845113595133469655,factors⟩

theorem normal_eq : normal chi = raw := by
  have hs : ⌊chi * (unit : ℚ)⌋₊ = 58845113595133469655 := by
    apply (Nat.floor_eq_iff (by norm_num [chi, unit])).mpr
    norm_num [chi, unit]
  rw [normal, hs]
  rfl

theorem hraw : Valid raw := validTable _ rfl (by decide +kernel)
abbrev cfg := (table raw hraw).bins
theorem radius : half raw = 48 := by decide +kernel
theorem unit_step : cfg.shift = 0 := by decide +kernel

def binSum (n : ℕ) := Extension.accum (fun i => bin raw i) n

theorem cumulative (i : ℕ) (hi : i ≤ 97) :
    cfg.weights.cumulative i = binSum i := by
  induction i with
  | zero =>
    refine Finset.sum_eq_zero fun z hz => ite_eq_right ?_
    have := (Finset.mem_Icc.mp hz).1
    omega
  | succ i ih =>
    rw [Nat.cast_succ, CDT.Weights.cumulative_succ, ih (by omega)]
    · rfl
    change (i : ℤ) ∈ Finset.Icc ((half raw:ℤ) - half raw) ((half raw:ℤ) + half raw)
    rw [radius, Finset.mem_Icc]
    omega

theorem total_eq : cfg.weights.total = binSum 97 := by
  rw [← cumulative _ le_rfl]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' := (Finset.mem_Icc.mp hz).2
  change z ≤ (half raw:ℤ) + half raw at hz'
  rw [radius] at hz'
  exact (ite_eq_left (show z < ((97:ℕ) : ℤ) by omega)).symm

/-- The raw reciprocal, 70 factors and every bin including the empty
sentinel are evaluated by the kernel. -/
theorem counts : cfg.weights.total = 147502825561434639955 ∧
    cfg.weights.cumulative 55 = 147502825561434639227 ∧
    cfg.weights.cumulative 63 = 147502825561434639955 := by
  have e : binSum 97 = 147502825561434639955 ∧ binSum 55 = 147502825561434639227 ∧
      binSum 63 = 147502825561434639955 := by decide +kernel
  exact ⟨total_eq.trans e.1, (cumulative 55 (by decide)).trans e.2.1,
    (cumulative 63 (by decide)).trans e.2.2⟩

theorem bin_rank {c : ℕ} (C : CDT.Block.Config c) (u : Fin (2^64)) (t : ℤ) :
    0 ≤ C.weights.findBin 64 u ∧ (C.weights.findBin 64 u < t ↔
      u.val * C.weights.total / 2^64 < C.weights.cumulative t) := by
  let tbl := C.weights.ranked 64
  let j := tbl.lookup u
  have hj := (Finset.mem_filter.mp (show j ∈ tbl.hits u from Finset.min'_mem _ _)).1
  have hs := (tbl.lookup_iff u j hj).mp rfl
  rw [C.weights.findBin_eq, ← C.weights.rank_lt]
  change 0 ≤ j ∧ (j < t ↔ u.val < tbl.cut t)
  refine ⟨by have := (Finset.mem_Icc.mp hj).1; omega, ?_⟩
  constructor
  · intro h
    exact hs.2.trans_le (tbl.mono (by omega))
  · intro h
    exact lt_of_not_ge (fun e => (not_lt.mpr ((tbl.mono e).trans hs.1)) h)

def freshValue (w : Tape) :=
  CDT.Block.point cfg (cfg.weights.findBin 64 (headCoins w).1) 0

theorem value_le (w : Tape) (k : ℕ) :
    (freshValue w).natAbs ≤ k ↔
      (headCoins w).1.val * cfg.weights.total / 2^64 < cfg.weights.cumulative (2*k+1) := by
  obtain ⟨hn,h⟩ := bin_rank cfg (headCoins w).1 (2*k+1)
  rw [← h, freshValue, CDT.Block.point, unit_step, show cfg.base = 0 by decide +kernel]
  simp only [pow_zero, Nat.cast_one, mul_one, Nat.cast_zero, add_zero, zero_add]
  split <;> omega

theorem noisy_rank (w : Tape) : (freshValue w).natAbs ≤ 27 ↔ rankOK 91 w := by
  rw [value_le, counts.1, show 2*((27:ℕ):ℤ)+1 = 55 by decide,
    counts.2.1, Nat.div_lt_iff_lt_mul (by decide)]
  unfold rankOK
  omega

theorem calendar_rank (w : Tape) : (freshValue w).natAbs ≤ 31 := by
  rw [value_le, counts.1, show 2*((31:ℕ):ℤ)+1 = 63 by decide,
    counts.2.2, Nat.div_lt_iff_lt_mul (by decide)]
  have := (headCoins w).1.isLt
  omega

theorem fresh_read (w : Tape) (a : ℕ) :
    gaussian (normal chi) w a = some (freshValue (slot w a db)) := by
  rw [normal_eq, gaussian, dite_eq_left hraw, sample_first _ unit_step]
  rfl

def within (k : ℕ) (w : Tape) := (freshValue w).natAbs ≤ k

theorem noisy_mass :
    (fair db).toOuterMeasure {w | ¬within 27 w} = (91 : ℝ≥0∞) / (2^64 : ℕ) := by
  simp only [within, noisy_rank]
  exact rank_law 91 (by decide)

theorem calendar_mass : (fair db).toOuterMeasure {w | ¬within 31 w} = 0 := by
  simp [within,calendar_rank]

theorem checked_sample {q k : ℕ} {z : ℤ} {o : Option ℤ}
    (h : o = some z) (hc : z.natAbs ≤ k) :
    ∃ t : ZMod q, (do
      let v ← o
      if (some k).any (fun a => decide (a < v.natAbs)) then none else some (v : ZMod q)) =
        some t := by
  rw [h]
  change ∃ t, (if decide (k < z.natAbs) = true then none else some (z : ZMod q)) = some t
  rw [ite_eq_right (fun he => (not_lt.mpr hc) (of_decide_eq_true he))]
  exact ⟨_,rfl⟩

theorem fresh_some {w : Tape} {a k : ℕ} (q n : ℕ)
    (h : ∀ i : Fin n, within k (slot w (a+i.val*db) db)) :
    ∃ z, noisePoly factors n q chi (some k) w a = some z := by
  rw [noisePoly, ite_eq_right (by norm_num [chi] : chi ≠ 0)]
  apply gather_some
  intro i
  exact checked_sample (q := q) (fresh_read w (a+i.val*db)) (h i)

#print axioms counts
#print axioms noisy_mass
#print axioms calendar_mass
#print axioms fresh_some
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

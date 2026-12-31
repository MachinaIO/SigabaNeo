import SigabaNeoStd.Lattices.Trapdoor.MP12.VonNeumann.Defs

/-!
# The acceptance recurrence of the comparison chain

With `c = (m / L)² / L`, the acceptance probability after `j + 1` triples at a threshold
`a ≤ L` is `1 - c * ∑ r < a, p j r`.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.VonNeumann

open Finset

variable {L : ℕ} [NeZero L]

/-- The probability that `j` triples accept at threshold `a`. -/
noncomputable def prob (L : ℕ) [NeZero L] (m j a : ℕ) : ℝ :=
  (((triples L j).map (run m a)) true).toReal

theorem prob_zero (m a : ℕ) : prob L m 0 a = 1 := by
  simp [prob, PMF.pure_map]

private theorem toReal_uniform_bind (f : Fin L → PMF Bool) (b : Bool) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin L)).bind f) b).toReal =
      (L : ℝ)⁻¹ * ∑ i : Fin L, ((f i) b).toReal := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ => PMF.apply_ne_top _ _]

private theorem map_run_succ (m j a : ℕ) :
    (triples L (j + 1)).map (run m a) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin L)).bind fun u =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin L)).bind fun v =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin L)).bind fun r =>
        if step m a u v r then ((triples L j).map (run m r)).map not else PMF.pure true := by
  rw [triples_succ_bind]
  simp only [PMF.map_bind, PMF.pure_map, run_cons]
  refine congrArg _ (funext fun u => congrArg _ (funext fun v => congrArg _ (funext fun r => ?_)))
  by_cases h : step m a u v r
  · simp only [h, ite_true, PMF.map_comp]
    rfl
  · simp [h]

private theorem toReal_map_not (p : PMF Bool) :
    ((p.map not) true).toReal = 1 - (p true).toReal := by
  have h1 : (p.map not) true = p false := by
    rw [PMF.map_apply, tsum_fintype]
    simp
  have h2 : p false + p true = 1 := by
    have := p.tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool, add_comm] at this
  have h3 : (p false).toReal + (p true).toReal = 1 := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h2]
    simp
  rw [h1]
  linarith

omit [NeZero L] in
private theorem sum_fin_lt_one {m : ℕ} (hm : m ≤ L) :
    ∑ u : Fin L, (if (u : ℕ) < m then (1 : ℝ) else 0) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then (1 : ℝ) else 0) L, ← Finset.sum_filter]
  have : (range L).filter (fun i => i < m) = range m := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  simp [this]

omit [NeZero L] in
private theorem sum_fin_lt {a : ℕ} (ha : a ≤ L) (q : ℕ → ℝ) :
    ∑ r : Fin L, (if (r : ℕ) < a then q r else 0) = ∑ r ∈ range a, q r := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < a then q i else 0) L, ← Finset.sum_filter]
  have : (range L).filter (fun i => i < a) = range a := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [this]

private theorem sum_core {m a : ℕ} (hm : m ≤ L) (ha : a ≤ L) (q : ℕ → ℝ) :
    (L : ℝ)⁻¹ * ∑ u : Fin L, (L : ℝ)⁻¹ * ∑ v : Fin L, (L : ℝ)⁻¹ * ∑ r : Fin L,
        (if step m a u v r then 1 - q r else 1) =
      1 - ((m : ℝ) / L) ^ 2 / L * ∑ r ∈ range a, q r := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have key (u v r : Fin L) : (if step m a u v r then 1 - q r else 1) =
      1 - (if (u : ℕ) < m then (1 : ℝ) else 0) * (if (v : ℕ) < m then (1 : ℝ) else 0) *
        (if (r : ℕ) < a then q r else 0) := by
    unfold step
    by_cases h1 : (u : ℕ) < m <;> by_cases h2 : (v : ℕ) < m <;> by_cases h3 : (r : ℕ) < a <;>
      simp [h1, h2, h3]
  simp only [key, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_one]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_fin_lt ha q, sum_fin_lt_one hm]
  field_simp

/-- One more triple applies the summation operator to the acceptance probabilities. -/
theorem prob_succ {m a : ℕ} (hm : m ≤ L) (ha : a ≤ L) (j : ℕ) :
    prob L m (j + 1) a = 1 - ((m : ℝ) / L) ^ 2 / L * ∑ r ∈ range a, prob L m j r := by
  rw [← sum_core hm ha]
  unfold prob
  rw [map_run_succ]
  simp only [toReal_uniform_bind]
  refine congrArg _ (Finset.sum_congr rfl fun u _ => congrArg _
    (Finset.sum_congr rfl fun v _ => congrArg _ (Finset.sum_congr rfl fun r _ => ?_)))
  by_cases h : step m a u v r
  · simp only [h, ite_true, toReal_map_not]
  · simp [h]

end SigabaNeo.Lattices.Trapdoor.MP12.VonNeumann

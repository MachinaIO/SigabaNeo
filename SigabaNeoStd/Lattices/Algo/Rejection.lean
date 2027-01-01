import CslibFrontier.Probability.PMF.Uniform

/-! # Exact finite rejection sampling

The accepted part of one draw consists of complete blocks of residues.
The last incomplete block is discarded. Exhaustion is an observable
outcome, even for a fixed maximum number of draws.
-/
namespace SigabaNeo.Lattices.Algo.Rejection
open Cslib.Probability.PMF
open scoped ENNReal

variable (N q : ℕ) [NeZero q]

def first : (t : ℕ) → (Fin t → Fin N) → Option (Fin q)
  | 0, _ => none
  | t+1, r => if (r 0).val < N / q * q then some (Fin.ofNat q (r 0).val)
      else first t (fun i => r i.succ)

variable [NeZero N]

noncomputable def law (t : ℕ) : PMF (Option (Fin q)) :=
  (uniformOfFintype (Fin t → Fin N)).map (first N q t)

noncomputable def failure : ℝ≥0∞ := ↑(N % q) / (N : ℝ≥0∞)

theorem failure_eq (M n : ℕ) [NeZero n] [NeZero M] :
    failure M n = ENNReal.ofReal (((M % n : ℕ) : ℝ) / (M : ℝ)) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  rw [failure, ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

noncomputable def hit : ℝ≥0∞ := ↑(N / q) / (N : ℝ≥0∞)

private def blocks : ((Fin (N / q) × Fin q) ⊕ Fin (N % q)) ≃ Fin N :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.div_add_mod' N q)))

private theorem step (t : ℕ) (a : Fin N) :
    (uniformOfFintype (Fin t → Fin N)).map (fun r =>
      first N q (t+1) (Fin.cons a r)) =
    if a.val < N / q * q then PMF.pure (some (Fin.ofNat q a.val)) else law N q t := by
  simp only [first, Fin.cons_zero, Fin.cons_succ]
  split
  · exact PMF.map_const _ _
  · rfl

private theorem mass (t : ℕ) (z : Option (Fin q)) :
    law N q (t+1) z = (if z = none then 0 else hit N q) + failure N q * law N q t z := by
  have pass (i : Fin (N/q)) (j : Fin q) :
      (blocks N q (.inl (i,j))).val < N/q*q := (finProdFinEquiv (i,j)).isLt
  have value (i : Fin (N/q)) (j : Fin q) :
      Fin.ofNat q (blocks N q (.inl (i,j))).val = j := by
    apply Fin.ext
    change (j.val + q*i.val) % q = j.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have fail (i : Fin (N%q)) : ¬ (blocks N q (.inr i)).val < N/q*q :=
    Nat.not_lt.mpr (Nat.le_add_right _ i.val)
  have split :
      law N q (t+1) = (uniformOfFintype (Fin N)).bind (fun a =>
        (uniformOfFintype (Fin t → Fin N)).map fun r => first N q (t+1) (Fin.cons a r)) := by
    rw [law, ← uniformOfFintype_map_equiv (Fin.consEquiv (n := t) (fun _ => Fin N)),
      PMF.map_comp, uniformOfFintype_bind_map]
    rfl
  rw [split, PMF.bind_apply, tsum_fintype, ← Equiv.sum_comp (blocks N q), Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [step, pass, value, fail, ↓reduceIte, uniformOfFintype_apply, Fintype.card_fin,
    PMF.pure_apply]
  cases z <;> simp [mul_ite, hit, failure, div_eq_mul_inv, mul_assoc]

private theorem empty : law N q 0 = PMF.pure none := PMF.map_const _ _

/-- The probability of using the entire budget without accepting. -/
theorem law_none (t : ℕ) : law N q t none = failure N q ^ t := by
  induction t with
  | zero => simp [empty]
  | succ t ih => rw [mass, ih, ite_eq_left rfl, zero_add, pow_succ']

/-- All residues have the same probability. Each term corresponds to the
number of rejected words before the first successful draw. -/
theorem law_some (t : ℕ) (z : Fin q) :
    law N q t (some z) = ∑ i ∈ Finset.range t, failure N q ^ i * hit N q := by
  induction t with
  | zero => simp [empty]
  | succ t ih =>
    rw [mass, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Option.some_ne_none, ↓reduceIte, pow_zero, one_mul, pow_succ', mul_assoc, add_comm]

end SigabaNeo.Lattices.Algo.Rejection

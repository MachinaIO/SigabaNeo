import SigabaNeo.Trusted.Growth

namespace SigabaNeo
open Filter Topology

/-- All sufficiently large indices satisfy both sides for each positive coefficient slack. -/
structure TightCost (cost : ℕ → ℕ) (t : Growth) : Prop where
  upper : CostLe cost t
  lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, t.bound (-ε) n ≤ (cost n : ℝ)

/-- Every certified upper rate covers the tight rate. -/
theorem TightCost.le_of_upper {f : ℕ → ℕ} {t u : Growth} (ht : TightCost f t)
    (hu : CostLe f u) : t ≤ u := by
  by_contra! h
  obtain ⟨δ, η, hδ, hη, _, sep⟩ := Growth.separates h zero_lt_one
  obtain ⟨n, hn⟩ := (sep.and ((hu δ hδ).and (ht.lower η hη))).exists
  exact (not_lt_of_ge (hn.2.2.trans hn.2.1)) hn.1

theorem TightCost.unique {f : ℕ → ℕ} {t u : Growth} (ht : TightCost f t)
    (hu : TightCost f u) : t = u :=
  le_antisymm (ht.le_of_upper hu.upper) (hu.le_of_upper ht.upper)

theorem Growth.polynomial_bound {a : ℚ} (ha : 0 < a) (s : ℝ) {n : ℕ} (hn : 0 < n) :
    (Growth.polynomial a ha).bound s n = (n : ℝ)^((a : ℝ) + s) := by
  simp only [Growth.bound, Growth.scale, Growth.polynomial, Rat.cast_zero, Rat.cast_one,
    Real.rpow_zero, Real.rpow_one, one_mul]
  rw [mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)]

/-- An eventual power lower bound with a fixed positive factor suffices for tightness. -/
theorem TightCost.of_polynomial {f : ℕ → ℕ} {a : ℚ} (ha : 0 < a)
    (hu : CostLe f (.polynomial a ha)) (C : ℝ)
    (hl : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(a : ℝ) ≤ C * (f n : ℝ)) :
    TightCost f (.polynomial a ha) := by
  refine ⟨hu, fun ε hε => ?_⟩
  have large := ((tendsto_rpow_atTop hε).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop C
  filter_upwards [hl, large, eventually_gt_atTop (0 : ℕ)] with n h hlarge hn
  rw [Growth.polynomial_bound ha _ hn, ← sub_eq_add_neg, Real.rpow_sub (by exact_mod_cast hn)]
  apply (div_le_iff₀ (by positivity)).mpr
  exact h.trans (mul_comm C _ ▸ mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg _))

/-- Positive values of `Growth` cannot describe a bounded cost tightly. -/
theorem TightCost.not_bounded {f : ℕ → ℕ} {t : Growth} (ht : TightCost f t)
    (K : ℕ) (hb : ∀ᶠ n in atTop, f n ≤ K) : False := by
  have hc : 0 < (t.c : ℝ) := by exact_mod_cast t.c_pos
  have he : 0 < (t.c : ℝ) / 2 := by positivity
  have grow : Tendsto (t.bound (-(t.c / 2 : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num : (1 : ℝ) < 2)).comp
      (t.scale_top.const_mul_atTop (show 0 < (t.c : ℝ) + -(t.c / 2 : ℝ) by linarith))
  obtain ⟨n, hn⟩ := ((grow.eventually_gt_atTop K).and ((ht.lower _ he).and hb)).exists
  exact (not_lt_of_ge (hn.2.1.trans (by exact_mod_cast hn.2.2))) hn.1

/-- A submission may also have bounded positive cost. This case ranks below each growing rate. -/
abbrev CostRate := WithBot Growth

def CostRate.Matches (f : ℕ → ℕ) : CostRate → Prop
  | none => ∃ K : ℕ, ∀ᶠ n in atTop, 0 < f n ∧ f n ≤ K
  | some t => TightCost f t

theorem CostRate.constant (k : ℕ) (hk : 0 < k) : CostRate.Matches (fun _ => k) ⊥ :=
  ⟨k, Eventually.of_forall fun _ => ⟨hk, le_rfl⟩⟩

end SigabaNeo

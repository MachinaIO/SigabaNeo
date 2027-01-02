import SigabaNeoStd.Lattices.Trapdoor.MP12.Dyadic.Weight

/-!
# The law of the finite Gaussian sampler

With an accurate test, the output of `draw` after `retries X` proposals is
within `2^(-X)` of the discrete Gaussian of parameter `width X`. The error
has three parts: the weight discrepancy on the range, the Gaussian mass
outside the range and the probability that no proposal is accepted.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

open scoped ENNReal
open Cslib.Probability
noncomputable section

variable {X : ℕ} {test : ℕ → PMF Bool}

/-! ### Numerical bounds -/

private theorem pow_ge (hX : 224 ≤ X) : 1000 * X^2 ≤ 2^X := by
  induction X, hX using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (n+1)^2 ≤ 2 * n^2 := by nlinarith
    calc 1000 * (n+1)^2 ≤ 1000 * (2 * n^2) := Nat.mul_le_mul_left _ h
      _ = 2 * (1000 * n^2) := by ring
      _ ≤ 2 * 2^n := Nat.mul_le_mul_left _ ih
      _ = 2^(n+1) := (pow_succ' 2 n).symm

private theorem exp_small {c : ℝ} (hX : 224 ≤ X) (hc : 15/16 ≤ c) :
    Real.exp (-(c * X)) ≤ 1 / 2^X / 50 := by
  have hx : (224 : ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (2 : ℝ)^X = Real.exp (X * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have h50 : (50 : ℝ) ≤ Real.exp 52 := by linarith [Real.add_one_le_exp 52]
  rw [div_div, le_div_iff₀ (by positivity), h2]
  calc _ ≤ Real.exp (-(c * X)) * (Real.exp (X * Real.log 2) * Real.exp 52) := by gcongr
    _ = Real.exp (-(c * X) + (X * Real.log 2 + 52)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by
        nlinarith [Real.log_two_lt_d9, mul_nonneg (sub_nonneg.2 hc) (by linarith : (0:ℝ) ≤ X),
          mul_nonneg (by linarith : (0:ℝ) ≤ X) (sub_nonneg.2 Real.log_two_lt_d9.le)])
    _ = 1 := Real.exp_zero

/-- The weight discrepancy on the range and the Gaussian mass outside. -/
def errR (X : ℕ) : ℝ :=
  2 * (W X : ℝ) * (10 * X / (L X : ℝ)) + Real.exp (-(15/16 * X)) * (4 * width X * (1 + ε 0))

/-- A lower bound on the Gaussian mass. -/
def massR (X : ℕ) : ℝ := width X * (1 - ε 0)

private theorem ε_le : ε 0 ≤ 1/100 := by
  unfold ε
  apply one_div_le_one_div_of_le (by norm_num)
  norm_num

private theorem bounds (hX : 224 ≤ X) : 0 ≤ errR X ∧ 0 < massR X ∧
    errR X ≤ massR X * (1 / 2^X / 2) ∧ (W X : ℝ) / (2 * X) ≤ massR X - errR X := by
  have hx : (224 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hW : (0 : ℝ) < W X := by exact_mod_cast W_pos X
  have he0 := ε_pos 0
  have he := ε_le
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (Real.pi / (X : ℝ)) := ⟨_, rfl⟩
  have hs : 1 / (X : ℝ) ≤ σ := hσ ▸ inv_le_sqrt (by omega)
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hs
  have hXσ : 1 ≤ X * σ := by
    have := mul_le_mul_of_nonneg_left hs hx0.le
    rwa [mul_one_div_cancel hx0.ne'] at this
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / 2^X := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ by positivity
  have hp : 1000 * (X : ℝ)^2 * u ≤ 1 := by
    have h : (1000 : ℝ) * X^2 ≤ 2^X := by exact_mod_cast pow_ge hX
    rw [hu, mul_one_div]
    exact (div_le_one (by positivity)).2 h
  have hη := exp_small hX (le_refl (15/16 : ℝ))
  rw [← hu] at hη
  obtain ⟨η, hη'⟩ : ∃ η, η = Real.exp (-(15/16 * X)) := ⟨_, rfl⟩
  rw [← hη'] at hη
  have hη0 : 0 < η := hη' ▸ Real.exp_pos _
  have hδ : 10 * X / (L X : ℝ) = 10 * X * u^2 := by
    rw [hu, L]
    push_cast
    rw [mul_comm 2 X, pow_mul, div_pow, one_pow, mul_one_div]
  have hu1 : u ≤ 1/1000 := by nlinarith
  -- twice the discrepancy relative to the width
  have h1 : 2 * (10 * X * u^2) ≤ σ * u / 50 := by
    have a : 20 * X * u^2 ≤ 20 * X * u^2 * (X * σ) :=
      le_mul_of_one_le_right (by positivity) hXσ
    have b : 1000 * (X : ℝ)^2 * u * (σ * u) ≤ 1 * (σ * u) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    nlinarith
  have h2 : η * (4 * σ * (1 + ε 0)) ≤ σ * u * (9/100) := by
    have a : η * (4 * σ * (1 + ε 0)) ≤ u / 50 * (4 * σ * (1 + 1/100)) := by gcongr
    nlinarith [mul_pos hσ0 hu0]
  have key : 2 * (10 * X * u^2) + η * (4 * σ * (1 + ε 0)) ≤ σ * (1 - ε 0) * (u / 2) := by
    nlinarith [mul_pos hσ0 hu0, mul_nonneg (mul_pos hσ0 hu0).le (sub_nonneg.2 he)]
  have hE : errR X = W X * (2 * (10 * X * u^2) + η * (4 * σ * (1 + ε 0))) := by
    rw [errR, width, hδ, ← hσ, ← hη']
    ring
  have hM : massR X = W X * (σ * (1 - ε 0)) := by
    rw [massR, width, ← hσ]
    ring
  have hM0 : 0 < massR X := hM ▸ by nlinarith [mul_pos hW hσ0]
  have hEM : errR X ≤ massR X * (u / 2) := by
    calc errR X = W X * (2 * (10 * X * u^2) + η * (4 * σ * (1 + ε 0))) := hE
      _ ≤ W X * (σ * (1 - ε 0) * (u / 2)) := mul_le_mul_of_nonneg_left key hW.le
      _ = massR X * (u / 2) := by rw [hM]; ring
  refine ⟨hE ▸ by positivity, hM0, hu ▸ hEM, ?_⟩
  have hlow : 1 / (2 * (X : ℝ)) ≤ σ * (1 - ε 0) * (1 - u / 2) := by
    have a : 1 / (X : ℝ) * ((1 - 1/100) * (1 - 1/1000/2)) ≤ σ * ((1 - ε 0) * (1 - u / 2)) :=
      mul_le_mul hs (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
        (by norm_num) hσ0.le
    have b : 1 / (2 * (X : ℝ)) = 1 / (X : ℝ) * (1/2) := by field_simp
    rw [b]
    nlinarith [one_div_pos.2 hx0]
  calc (W X : ℝ) / (2 * X) = W X * (1 / (2 * (X : ℝ))) := by rw [mul_one_div]
    _ ≤ W X * (σ * (1 - ε 0) * (1 - u / 2)) := mul_le_mul_of_nonneg_left hlow hW.le
    _ = massR X - massR X * (u / 2) := by rw [hM]; ring
    _ ≤ _ := by linarith

/-! ### The unnormalized weights -/

/-- The pointwise distance between the proposal weight and the Gaussian weight. -/
def err (X : ℕ) (z : ℤ) : ℝ≥0∞ :=
  if z ∈ range X then ENNReal.ofReal (10 * X / (L X : ℝ)) else ENNReal.ofReal (gauss X z)

private theorem weights (hacc : Accurate X test) (z : ℤ) :
    attempt X test (some z) * (2 * (W X : ℝ≥0∞)) ≤ ENNReal.ofReal (gauss X z) + err X z ∧
    ENNReal.ofReal (gauss X z) ≤ attempt X test (some z) * (2 * (W X : ℝ≥0∞)) + err X z := by
  unfold err
  by_cases hz : z ∈ range X
  · obtain ⟨sign, m, rfl⟩ := exists_point hz
    have h := abs_le.1 (weight_close hacc sign m)
    have hg : 0 ≤ gauss X (point sign m) := (Real.exp_pos _).le
    have hd : (0 : ℝ) ≤ 10 * X / (L X : ℝ) := by positivity
    have hp : test (high X m) true ^ X = ENNReal.ofReal ((test (high X m) true).toReal ^ X) := by
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    simp only [hz, ite_true]
    rw [attempt_point, hp, ← ENNReal.ofReal_add hg hd,
      ← ENNReal.ofReal_add (pow_nonneg ENNReal.toReal_nonneg _) hd]
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩
  · simp only [hz, ite_false]
    rw [attempt_outside hz, zero_mul, zero_add]
    exact ⟨zero_le, le_rfl⟩

private theorem rho_wide (hX : 1 ≤ X) (z : ℤ) : rho (((z : ℝ) - 0)^2 / (4 * width X)^2) =
    ENNReal.ofReal (Real.exp (-(X : ℝ) * ((z : ℝ) / (W X : ℝ))^2 / 16)) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hw : (0 : ℝ) < W X := by exact_mod_cast W_pos X
  rw [sub_zero, rho, width, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  congr 2
  field_simp
  ring

private theorem outside {z : ℤ} (hz : z ∉ range X) : gauss X z ≤
    Real.exp (-(15/16 * X)) * Real.exp (-(X : ℝ) * ((z : ℝ) / (W X : ℝ))^2 / 16) := by
  have hw : (0 : ℝ) < W X := by exact_mod_cast W_pos X
  have h : (W X : ℤ)^2 ≤ z^2 := by
    rw [range, Finset.mem_Ico, not_and_or] at hz
    rcases hz with h | h <;> nlinarith
  have hr : ((W X : ℕ) : ℝ)^2 ≤ (z : ℝ)^2 := by exact_mod_cast h
  have ht : 1 ≤ ((z : ℝ) / (W X : ℝ))^2 := by
    rw [div_pow]
    exact (one_le_div (by positivity)).2 hr
  rw [gauss, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) X) (sub_nonneg.2 ht)]

private theorem card_range (X : ℕ) : ((range X).card : ℝ≥0∞) = 2 * (W X : ℝ≥0∞) := by
  rw [range, Int.card_Ico]
  have h : ((W X : ℤ) - -(W X : ℤ)).toNat = 2 * W X := by omega
  rw [h]
  push_cast
  rfl

theorem err_sum (hX : 224 ≤ X) : ∑' z, err X z ≤ ENNReal.ofReal (errR X) := by
  have hw := width_ge X hX
  have hb := (scalar_band (ℓ := 0) (s := 4 * width X)
    (by unfold floorWidth amp; norm_num; linarith) 0).2
  rw [pow_one, upper, ← ENNReal.ofReal_mul (by linarith)] at hb
  have hd : (0 : ℝ) ≤ 10 * X / (L X : ℝ) := by positivity
  calc ∑' z, err X z ≤ ∑' z : ℤ, ((if z ∈ range X then ENNReal.ofReal (10 * X / (L X : ℝ)) else 0) +
        ENNReal.ofReal (Real.exp (-(15/16 * X))) * rho (((z : ℝ) - 0)^2 / (4 * width X)^2)) := by
        refine tsum_le_tsum fun z ↦ ?_
        unfold err
        split_ifs with hz
        · exact le_self_add
        · rw [zero_add, rho_wide (by omega), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (outside hz)
    _ = 2 * (W X : ℝ≥0∞) * ENNReal.ofReal (10 * X / (L X : ℝ)) +
        ENNReal.ofReal (Real.exp (-(15/16 * X))) * scalarMass (4 * width X) 0 := by
        rw [tsum_add, ENNReal.tsum_mul_left, tsum_eq_sum (s := range X)
          (fun z hz ↦ by simp [hz]), Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const,
          nsmul_eq_mul, card_range]
        rfl
    _ ≤ 2 * (W X : ℝ≥0∞) * ENNReal.ofReal (10 * X / (L X : ℝ)) +
        ENNReal.ofReal (Real.exp (-(15/16 * X))) *
          ENNReal.ofReal (4 * width X * (1 + ε 0)) := by gcongr
    _ = ENNReal.ofReal (errR X) := by
        have h2 : 2 * (W X : ℝ≥0∞) = ENNReal.ofReal (2 * (W X : ℝ)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
          norm_num
        rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (Real.exp_pos _).le (by nlinarith [ε_pos 0])), errR]

theorem mass_ge (hX : 224 ≤ X) : ENNReal.ofReal (massR X) ≤ scalarMass (width X) 0 := by
  have hw := width_ge X hX
  have hb := (scalar_band (ℓ := 0) (s := width X)
    (by unfold floorWidth amp; norm_num; linarith) 0).1
  rwa [pow_one, lower, ← ENNReal.ofReal_mul (by linarith)] at hb

/-! ### Acceptance and the main theorem -/

theorem accept_ge (hX : 224 ≤ X) (hacc : Accurate X test) :
    ENNReal.ofReal (1 / (4 * X)) ≤ accept X test := by
  obtain ⟨hE0, hM0, -, hlow⟩ := bounds hX
  have hx : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h2 : 2 * (W X : ℝ≥0∞) = ENNReal.ofReal (2 * (W X : ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  have hsum : scalarMass (width X) 0 ≤ accept X test * (2 * (W X : ℝ≥0∞)) + ∑' z, err X z := by
    rw [accept, ← ENNReal.tsum_mul_right, ← tsum_add]
    refine tsum_le_tsum fun z ↦ ?_
    rw [rho_width (by omega)]
    exact (weights hacc z).2
  have h : ENNReal.ofReal (massR X - errR X) ≤ accept X test * (2 * (W X : ℝ≥0∞)) := by
    rw [ENNReal.ofReal_sub _ hE0]
    exact tsub_le_iff_right.2 ((mass_ge hX).trans (hsum.trans (by gcongr; exact err_sum hX)))
  have hW : (0 : ℝ) < W X := by exact_mod_cast W_pos X
  have h3 : ENNReal.ofReal (1 / (4 * X)) * (2 * (W X : ℝ≥0∞)) ≤
      accept X test * (2 * (W X : ℝ≥0∞)) := by
    refine le_trans ?_ h
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (le_of_eq ?_) hlow
    field_simp
    ring
  refine (ENNReal.mul_le_mul_iff_left ?_ ?_).1 h3
  · rw [h2]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · rw [h2]
    exact ENNReal.ofReal_ne_top

theorem fail_le (hX : 224 ≤ X) (hacc : Accurate X test) :
    attempt X test none ^ retries X ≤ ENNReal.ofReal (Real.exp (-(2 * X))) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have ha : (0 : ℝ) ≤ 1 / (4 * X) := by positivity
  have h1 : (1 : ℝ) / (4 * X) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (224 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have h : attempt X test none ≤ ENNReal.ofReal (1 - 1 / (4 * X)) := by
    rw [ENNReal.ofReal_sub _ ha, ENNReal.ofReal_one]
    rw [ENNReal.eq_sub_of_add_eq (accept_ne_top X test)
      ((add_comm _ _).trans (accept_add X test))]
    exact tsub_le_tsub_left (accept_ge hX hacc) _
  refine (pow_le_pow_left' h _).trans ?_
  rw [← ENNReal.ofReal_pow (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  have he := Real.one_sub_le_exp_neg (1 / (4 * (X : ℝ)))
  refine (pow_le_pow_left₀ (by linarith) he _).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul, retries]
  congr 1
  push_cast
  field_simp
  ring

/-- The sampler is within `2^(-X)` of the discrete Gaussian of parameter `width X`. -/
theorem draw_close (hX : 224 ≤ X) (hacc : Accurate X test) :
    CloseTo (draw X test (retries X)) (scalar (width_ge X hX) 0)
      (ENNReal.ofReal (1 / (2 : ℝ)^X)) := by
  obtain ⟨hE0, hM0, hEM, -⟩ := bounds hX
  have hx : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have ha := accept_ge hX hacc
  have h0 : accept X test ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) ha).ne'
  have hW0 : 2 * (W X : ℝ≥0∞) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (W_pos X).ne')
  have hWt : 2 * (W X : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
  have h1 := draw_accepted X test h0 (retries X)
  have h2 : CloseTo (accepted X test h0) (scalar (width_ge X hX) 0)
      ((∑' z, err X z) / scalarMass (width X) 0) :=
    closeTo_of_weights (M := accept X test * (2 * (W X : ℝ≥0∞)))
      (u := fun z ↦ attempt X test (some z) * (2 * (W X : ℝ≥0∞)))
      (v := fun z : ℤ ↦ rho (((z : ℝ) - 0)^2 / width X ^ 2))
      (mul_ne_zero h0 hW0) (ENNReal.mul_ne_top (accept_ne_top X test) hWt)
      (scalar_pos _ _).ne' (scalar_finite (width_ge X hX) 0).ne
      (fun z ↦ by rw [← mul_assoc, accepted_weight])
      (scalar_weight (width_ge X hX) 0)
      (fun z ↦ by rw [rho_width (by omega)]; exact (weights hacc z).1)
      (fun z ↦ by rw [rho_width (by omega)]; exact (weights hacc z).2)
  refine (h1.trans h2).mono ?_
  have hf := fail_le hX hacc
  have hs := exp_small hX (by norm_num : (15/16 : ℝ) ≤ 2)
  have hu : (0 : ℝ) < 1 / 2^X := by positivity
  have hq : (∑' z, err X z) / scalarMass (width X) 0 ≤ ENNReal.ofReal (1 / 2^X / 2) := by
    refine (ENNReal.div_le_div (err_sum hX) (mass_ge hX)).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hM0]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' hM0).2 hEM)
  calc _ ≤ ENNReal.ofReal (1 / 2^X / 2) + ENNReal.ofReal (1 / 2^X / 2) :=
        add_le_add (hf.trans (ENNReal.ofReal_le_ofReal (by linarith))) hq
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- Every output lies in the range of one proposal. -/
theorem draw_range (n : ℕ) {z : ℤ} (hz : z ∈ (draw X test n).support) :
    -(W X : ℤ) ≤ z ∧ z < W X := by
  by_contra h
  have hr : z ∉ range X := by rwa [range, Finset.mem_Ico]
  have h0 : z ≠ 0 := by
    rintro rfl
    have := W_pos X
    omega
  exact (PMF.mem_support_iff _ _).1 hz (draw_eq_zero X test h0 (attempt_outside hr) n)

theorem draw_abs (n : ℕ) {z : ℤ} (hz : z ∈ (draw X test n).support) : |z| ≤ W X := by
  have h := draw_range n hz
  rw [abs_le]
  omega

end
end SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

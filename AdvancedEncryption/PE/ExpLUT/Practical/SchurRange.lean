import PE.ExpLUT.Practical.SpectralSampler

/-!
Range of Schur updates in Q64.64. Bound the sum of the absolute rank-one
contributions to an entry by the average of two diagonal energies.
This also controls the prefixes that occur during elimination.
-/
namespace AdvancedEncryption.ExpLUT.Practical.SchurRange

open LDL FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {A : Mat n} {F : Factors n}

private theorem diag (i : Fin n) {a b : ℝ} (hw : Window A a b) : (A i i).re ≤ b := by
  simpa [energy, form, mul_ite, ite_mul, apply_ite (fun x : ℂ => ‖x‖), ite_pow] using
    (hw (fun j => if j = i then 1 else 0)).2

private theorem cost_diag (i : Fin n) :
    (product F i i).re = ∑ k, F.D k * ‖F.L k i‖^2 := by
  rw [product, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rankOne, mul_comm (F.L k i), mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem rounded (z : ℂ) :
    ‖roundC 64 z - z‖ ≤ 2 * ulp 64 := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (quantize_error _ _) (quantize_error _ _))

private theorem mul_err (x y : ℂ) : ‖times 64 x y - x*y‖ ≤ 4 * ulp 64 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [times, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [sub_sub_sub_comm, add_sub_add_comm, show 4 * ulp 64 =
    (ulp 64 + ulp 64) + (ulp 64 + ulp 64) by ring]
  exact add_le_add ((abs_sub _ _).trans (add_le_add (quantize_error 64 _) (quantize_error 64 _)))
    ((abs_add_le _ _).trans (add_le_add (quantize_error 64 _) (quantize_error 64 _)))

def Safe (A : Mat n) (F : Factors n) : Prop :=
  ∀ i j,
    (∀ k, let x := F.L k i * (F.D k : ℂ)
          ‖x‖ < 2^64 ∧ ‖roundC 64 x‖ < 2^64 ∧
          ‖roundC 64 x‖ * ‖F.L k j‖ < 2^64 ∧
          ‖update 64 (F.D k) (F.L k i) (F.L k j)‖ < 2^64) ∧
    ∀ s : Finset (Fin n),
      ‖A i j - ∑ k ∈ s, update 64 (F.D k) (F.L k i) (F.L k j)‖ < 2^64

private theorem prefix_bound (hn : n ≤ 265) (hd : ∀ k, 0 ≤ F.D k ∧ F.D k ≤ 2^58)
    (hl : ∀ k i, ‖F.L k i‖ ≤ 10^9) (he : ∀ i, (product F i i).re ≤ 2^59)
    (ha : Near (product F) A 16) : Safe A F := by
  intro i j
  let R (k : Fin n) := rankOne (F.L k) (F.D k) i j
  let U (k : Fin n) := update 64 (F.D k) (F.L k i) (F.L k j)
  have hsum : ∑ k, ‖R k‖ ≤ 2^59 := by
    have h (k : Fin n) : ‖R k‖ ≤
        (F.D k * ‖F.L k i‖^2 + F.D k * ‖F.L k j‖^2) / 2 := by
      simp only [R, rankOne, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hd k).1]
      nlinarith only [mul_nonneg (hd k).1 (sq_nonneg (‖F.L k i‖ - ‖F.L k j‖))]
    apply (Finset.sum_le_sum (s := Finset.univ) fun k _ => h k).trans
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← cost_diag, ← cost_diag]
    linarith [he i, he j]
  have aux (k : Fin n) :
      ‖roundC 64 (F.L k i * F.D k)‖ * ‖F.L k j‖ ≤ ‖R k‖ + 1/2 := by
    let x := F.L k i * (F.D k : ℂ)
    have h := mul_le_mul_of_nonneg_right
      ((norm_le_norm_sub_add (roundC 64 x) x).trans (add_le_add (rounded x) le_rfl))
      (norm_nonneg (F.L k j))
    change ‖roundC 64 x‖ * _ ≤ ‖x * conj (F.L k j)‖ + _
    rw [norm_mul, Complex.norm_conj]
    unfold ulp at h
    linarith [hl k j]
  have hu (k : Fin n) : ‖U k‖ ≤ ‖R k‖ + 1 := by
    let x := roundC 64 (F.L k i * F.D k)
    let y := conj (F.L k j)
    have h := (norm_le_norm_sub_add (times 64 x y) (x*y)).trans
      (add_le_add (mul_err x y) le_rfl)
    rw [norm_mul, show ‖y‖ = ‖F.L k j‖ from Complex.norm_conj _] at h
    unfold ulp at h
    change ‖times 64 x y‖ ≤ _
    have a : ‖x‖ * ‖F.L k j‖ ≤ ‖R k‖ + 1/2 := aux k
    linarith
  constructor
  · intro k
    have hR := (Finset.single_le_sum (f := fun k => ‖R k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans hsum
    have hdi := he i
    rw [cost_diag] at hdi
    have e := (Finset.single_le_sum (f := fun k => F.D k * ‖F.L k i‖^2)
      (fun k _ => mul_nonneg (hd k).1 (sq_nonneg _)) (Finset.mem_univ k)).trans hdi
    let x := F.L k i * (F.D k : ℂ)
    have hx : ‖x‖ ≤ 2^59 := by
      unfold x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd k).1]
      nlinarith only [e, (hd k).2, mul_nonneg (hd k).1 (sq_nonneg (‖F.L k i‖-1))]
    have hr := (norm_le_norm_sub_add (roundC 64 x) x).trans (add_le_add (rounded x) hx)
    unfold ulp at hr
    exact ⟨by linarith, by linarith, (aux k).trans_lt (by linarith), (hu k).trans_lt (by linarith)⟩
  · intro s
    have a := norm_le_norm_sub_add (A i j) (product F i j)
    rw [norm_sub_rev] at a
    have b : ‖product F i j‖ ≤ 2^59 := (norm_sum_le _ R).trans hsum
    have hs : (s.card:ℝ) ≤ 265 := by exact_mod_cast (Finset.card_le_univ s).trans (by simpa using hn)
    have h : ‖∑ k ∈ s, U k‖ ≤ 2^59 + 265 := by
      refine (norm_sum_le s U).trans ((Finset.sum_le_sum (fun k _ => hu k)).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => norm_nonneg _)).trans hsum) hs
    exact (norm_sub_le _ _).trans_lt ((add_le_add (a.trans (add_le_add (ha i j) b)) h).trans_lt
      (by norm_num))

/-- The same window and precision hypotheses as LDL.elimination, with
the numerical parameter envelope containing both profiles. -/
theorem schur_safe {a b g B : ℝ} (hn : n ≤ 265) (hg : 10^9 ≤ g)
    (hb : 0 ≤ B) (hB : B ≤ 2^58) (ha : Herm A) (hw : Window A a b)
    (lo : g + n^2 * error 64 g B ≤ a) (hi : b + n^2 * error 64 g B ≤ B)
    : Safe A (factor 64 A) := by
  have hg' : 0 < g := by linarith
  obtain ⟨hd, hl, he⟩ := elimination 64 hg' hb ha hw lo hi
  have e : 0 ≤ error 64 g B := by unfold error localError sizeLimit ulp; positivity
  have hs : sizeLimit g B ≤ 10^9 := by
    unfold sizeLimit
    rw [← le_sub_iff_add_le, div_le_iff₀ hg']
    linarith
  have ne : n * error 64 g B ≤ 16 := by
    refine (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 265 by exact_mod_cast hn) e).trans ?_
    unfold error localError ulp
    linarith
  have h : Near (product (factor 64 A)) A 16 := fun i j => (he i j).trans ne
  refine prefix_bound hn (fun k => ⟨hg'.le.trans (hd k).1, (hd k).2.trans hB⟩)
    (fun k i => (hl k i).trans hs) ?_ h
  · intro i
    have hr := (Complex.abs_re_le_norm _).trans (h i i)
    rw [Complex.sub_re] at hr
    linarith [(abs_le.mp hr).2, diag i hw, mul_nonneg (sq_nonneg (n:ℝ)) e]

open SpectralSampler PreimageSampling

/-- Instantiate the update bounds at every decoded spectral block. -/
theorem block_safe {p : Params} (I : Input p) (P : Profile p)
    (hn : p.mBar ≤ 265) (hf : bits P = 64) {γ s : ℝ} (h : Margin I P γ s)
    (hg : 10^10 ≤ γ) (hb : base P ≤ 162000000000000000)
    (j : Fin p.n) (A : Mat p.mBar) (ha : Herm A)
    (he : Near A (covariance (base P) (alpha P) (block I P j))
      (inputError p.tau 64 (alpha P))) :
    Safe A (factor 64 A) := by
  have hp : 0 ≤ inputError p.tau 64 (alpha P) := by
    have := h.coeff
    unfold inputError ulp
    positivity
  have hw : Window A (γ - p.mBar * inputError p.tau 64 (alpha P))
      (base P + p.mBar * inputError p.tau 64 (alpha P)) := by
    intro x
    have e := abs_le.mp (he.form_bound hp x)
    have w := covariance_window h.coeff (h.bound j) h.gap x
    constructor <;> linarith
  have prec := h.precision
  rw [hf] at prec
  unfold Ready at prec
  have g := h.gap
  have pos := mul_nonneg h.coeff (sq_nonneg s)
  exact schur_safe (g := γ/2) (B := base P + γ/2) hn (by linarith) (by linarith)
    (by linarith) ha hw (by linarith) (by linarith)

end
end AdvancedEncryption.ExpLUT.Practical.SchurRange

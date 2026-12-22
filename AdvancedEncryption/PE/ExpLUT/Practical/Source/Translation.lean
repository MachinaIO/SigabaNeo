import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PE.ExpLUT.Practical.StabilityChecks

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Unit translations control the squared score. Summing the common term
on the left before cancellation keeps the coefficient close to one. -/

theorem exp_lower (t : ℝ) : 2 + t^2 ≤ Real.exp t + Real.exp (-t) := by
  have hh : |t| ≤ |Real.exp (t/2) - Real.exp (-(t/2))| := by
    have h₁ (a : ℝ) (ha : 0 ≤ a) : 2*a ≤ Real.exp a - Real.exp (-a) := by
      have hs := Real.self_le_sinh_iff.mpr ha
      rw [Real.sinh_eq] at hs
      linarith
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      linarith [h₁ (t/2) (by positivity),le_abs_self (Real.exp (t/2)-Real.exp (-(t/2)))]
    · rw [abs_of_nonpos ht]
      have hl := h₁ (-(t/2)) (by linarith)
      rw [neg_neg] at hl
      linarith [neg_le_abs (Real.exp (t/2)-Real.exp (-(t/2)))]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,sq_abs,sub_sq,sq (Real.exp _),sq (Real.exp _),mul_assoc,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at hs
  norm_num [show t/2+t/2=t by ring,show -(t/2)+ -(t/2) = -t by ring] at hs
  linarith

theorem score_raw (a t d A : ℝ) (hd : A*d ≤ 1) (ha : 1000 ≤ A) :
    A*t^2 * Real.exp a + (1.001*(2*A-1))*Real.exp a ≤
      1.001*A*(Real.exp (a+t-d/2)+Real.exp (a-t-d/2)) := by
  have hb : A-1/2 ≤ A*Real.exp (-d/2) := by
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d/2)) (by linarith : 0 ≤ A)]
  have he := mul_le_mul hb (exp_lower t) (by positivity) (by linarith)
  have ht : A*t^2 + 1.001*(2*A-1) ≤ 1.001*A*Real.exp (-d/2)*(Real.exp t+Real.exp (-t)) := by
    linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg t),sq_nonneg t]
  rw [show a+t-d/2 = a+(-d/2+t) by ring,show a-t-d/2 = a+(-d/2 + -t) by ring,
    Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left ht (Real.exp_pos a).le]

variable [DecidableEq ι] {Q R : Matrix ι ι ℝ} {N : ℕ} {u : Accuracy}

def score (Q : Matrix ι ι ℝ) (N : ℕ) (i : ι) (x : ι → ℤ) :=
  ((N:ℝ) * (Q⁻¹ *ᵥ realVec x) i)^2

theorem score_pair (hp : Q.PosDef) (hf : Floor Q N) (hn : 1000 ≤ (N:ℝ)^2)
    (x : ι → ℤ) (i : ι) :
    score Q N i x*density Q x + (1.001*(2*(N:ℝ)^2-1))*density Q x ≤
      1.001*(N:ℝ)^2*(density Q (x - jump 1 i) + density Q (x + jump 1 i)) := by
  let v : ι → ℝ := Pi.single i 1
  have he : realVec (jump 1 i) = v := by
    ext j; by_cases h : j = i <;> simp [jump,realVec,v,h]
  have hm : realVec (x - jump 1 i) = realVec x - v := by rw [← he]; ext; simp [realVec]
  have ha : realVec (x + jump 1 i) = realVec x + v := by rw [← he]; ext; simp [realVec]
  have hd : (N:ℝ)^2*quad Q⁻¹ v ≤ 1 := by
    have h := inverse_bound hp hf (Pi.single i 1)
    rw [dotProduct_single, Pi.single_eq_same, one_mul] at h
    exact h
  have ht : v ⬝ᵥ Q⁻¹ *ᵥ realVec x = (Q⁻¹ *ᵥ realVec x) i := by
    rw [dotProduct_comm]; unfold v; rw [dotProduct_single,mul_one]
  unfold density score
  rw [hm, ha,mul_pow, ← ht]
  convert score_raw (-quad Q⁻¹ (realVec x)/2) (v ⬝ᵥ Q⁻¹ *ᵥ realVec x) _ _ hd hn using 1
  simp only [quad,mulVec_sub,mulVec_add,sub_dotProduct,add_dotProduct,dotProduct_sub,
    dotProduct_add,adjoint hp.inv (realVec x) v]
  ring_nf

theorem score_sum (hp : Q.PosDef) (hf : Floor Q N) (hn : 1000 ≤ (N:ℝ)^2)
    (f : (∑' x, weight Q x) ≠ ∞) (i : ι) :
    let p := PMF.normalize _ (weight_pos Q) f
    ∑' x, ENNReal.ofReal (score Q N i x) * p x ≤ ENNReal.ofReal 1.001 := by
  intro p
  let A := 1.001*(2*(N:ℝ)^2-1)
  let B := 1.001*(N:ℝ)^2
  have ha : 0 ≤ A := by unfold A; linarith
  have hb : 0 ≤ B := by unfold B; positivity
  have h (x : ι → ℤ) :
      ENNReal.ofReal (score Q N i x)*p x + ENNReal.ofReal A*p x ≤
      ENNReal.ofReal B*(p (x-jump 1 i)+p (x+jump 1 i)) := by
    have he := ENNReal.ofReal_le_ofReal (score_pair hp hf hn x i)
    have hd (y : ι → ℤ) : 0 ≤ density Q y := (Real.exp_pos _).le
    have hs : 0 ≤ score Q N i x := sq_nonneg _
    rw [ENNReal.ofReal_add (mul_nonneg hs (hd x)) (mul_nonneg ha (hd x)),
      ENNReal.ofReal_mul hs,ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_add (hd _) (hd _)] at he
    simp only [p,PMF.normalize_apply,← mul_assoc,← add_mul]
    rw [← add_mul] at he
    exact mul_le_mul_left he _
  have he := tsum_le_tsum h
  have hm : (∑' x, p (x-jump 1 i)) = 1 := ((Equiv.subRight (jump 1 i)).tsum_eq p).trans p.tsum_coe
  have ha' : (∑' x, p (x+jump 1 i)) = 1 := ((Equiv.addRight (jump 1 i)).tsum_eq p).trans p.tsum_coe
  rw [tsum_add, ENNReal.tsum_mul_left,p.tsum_coe,mul_one,ENNReal.tsum_mul_left,
    tsum_add,hm,ha'] at he
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := A))).mp
  refine he.trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) ha,mul_add,mul_one,← ENNReal.ofReal_add hb hb]
  exact ENNReal.ofReal_le_ofReal (by unfold A B; linarith)

theorem inverse_tight (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N)
    (hu : u.d ≤ 1/1001) (h : Nearby u Q R N) (x : ι → ℝ) :
    (quad R⁻¹ x - quad Q⁻¹ x)/2 ≤
      0.5005*u.d * ∑ i, ((N:ℝ) * (Q⁻¹ *ᵥ x) i)^2 := by
  let a := Q⁻¹ *ᵥ x
  let b := R⁻¹ *ᵥ x
  have he := hf (b - Q⁻¹ *ᵥ x)
  rw [variation hp] at he
  have hq : quad R b = x ⬝ᵥ b := by
    rw [quad, show R *ᵥ b = x from inv_apply hr x, dotProduct_comm]
  have hn := (abs_le.mp (h b)).2
  rw [hq] at hn
  have hs : b ⬝ᵥ b ≤ 1.001 * (a ⬝ᵥ a) + 1001 * ((b-a) ⬝ᵥ (b-a)) := by
    have h₂ := dot_nonneg (b - (1.001:ℝ) • a)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h₂ ⊢
    linarith
  have eq : (∑ i, ((N:ℝ) * (Q⁻¹ *ᵥ x) i)^2) = (N:ℝ)^2 * (a ⬝ᵥ a) := by
    simp only [mul_pow, ← Finset.mul_sum]
    simp only [sq, dotProduct, a]
  rw [eq]
  change (x ⬝ᵥ b - quad Q⁻¹ x)/2 ≤ _
  change (N:ℝ)^2 * ((b-a) ⬝ᵥ (b-a)) ≤ _ at he
  linarith only [he, hn,
    mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg (N:ℝ)) u.nonneg),
    mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg (N:ℝ)) (dot_nonneg (b-a)))]

theorem tight_error (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N)
    (hu : u.d ≤ 1/1001) (h : Nearby u Q R N) (x : ι → ℤ) :
    weight Q x ≤ weight R x + ENNReal.ofReal (0.5005*u.d) *
      ∑' i, ENNReal.ofReal (score Q N i x)*weight Q x := by
  have hd := u.nonneg
  have he : density Q x ≤ density R x + 0.5005*u.d*∑ i, score Q N i x * density Q x := by
    let a := -quad Q⁻¹ (realVec x)/2
    let b := -quad R⁻¹ (realVec x)/2
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    rw [← Real.exp_add, sub_add_cancel] at ht
    have hi := mul_le_mul_of_nonneg_right (inverse_tight hp hr hf hu h (realVec x))
      (show 0 ≤ density Q x from (Real.exp_pos _).le)
    change (b-a+1) * density Q x ≤ density R x at ht
    unfold a b at ht
    rw [← Finset.sum_mul]
    unfold score
    linarith only [ht,hi]
  rw [tsum_fintype]
  have hs (i : ι) : 0 ≤ score Q N i x := sq_nonneg _
  have hx : 0 ≤ density Q x := (Real.exp_pos _).le
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (show 0 ≤ density R x from (Real.exp_pos _).le)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (hs i) hx)),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg (hs i) hx)] at hh
  simp_rw [ENNReal.ofReal_mul (hs _)] at hh
  exact hh

theorem tight_one (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N)
    (hn : 1000 ≤ (N:ℝ)^2) (hu : u.d ≤ 1/1001) (h : Nearby u Q R N)
    (f : (∑' x, weight Q x) ≠ ∞) (g : (∑' x, weight R x) ≠ ∞)
    (hz : (∑' x, weight R x) ≤ ∑' x, weight Q x) :
    CloseTo (PMF.normalize _ (weight_pos _) f) (PMF.normalize _ (weight_pos _) g)
      (ENNReal.ofReal (0.5011 * Fintype.card ι * u.d)) := by
  let p := PMF.normalize _ (weight_pos _) f
  rw [closeTo_iff_tsum_tsub_le]
  refine le_trans (b := ∑' x, ENNReal.ofReal (0.5005*u.d) *
    ∑' i, ENNReal.ofReal (score Q N i x)*p x) (tsum_le_tsum ?_) ?_
  · intro x
    apply tsub_le_iff_right.mpr
    simp only [p, PMF.normalize_apply]
    rw [add_comm]
    refine (mul_le_mul_left (tight_error hp hr hf hu h x) _).trans ?_
    rw [add_mul,mul_assoc,← ENNReal.tsum_mul_right]
    simp only [mul_assoc]
    exact add_le_add (mul_le_mul_right (ENNReal.inv_le_inv.mpr hz) _) le_rfl
  · rw [ENNReal.tsum_mul_left,tsum_comm]
    refine (mul_le_mul_right (tsum_le_tsum fun i => score_sum hp hf hn f i) _).trans ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hd := u.nonneg
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hd])

theorem tight_covariance (hp : Q.PosDef) (hr : R.PosDef) (hf : Floor Q N) (hg : Floor R N)
    (hn : 1000 ≤ (N:ℝ)^2) (hu : u.d ≤ 1/1001) (h : Nearby u Q R N)
    (f : (∑' x, weight Q x) ≠ ∞) (g : (∑' x, weight R x) ≠ ∞) :
    CloseTo (PMF.normalize _ (weight_pos _) f) (PMF.normalize _ (weight_pos _) g)
      (ENNReal.ofReal (0.5011 * Fintype.card ι * u.d)) := by
  rcases le_total (∑' x, weight R x) (∑' x, weight Q x) with he|he
  · exact tight_one hp hr hf hn hu h f g he
  · exact (tight_one hr hp hg hn hu h.symm g f he).symm

end
end AdvancedEncryption.ExpLUT.Practical.Source

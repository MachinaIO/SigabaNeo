import PE.ExpLUT.Practical.SpectralSampler
import PE.ExpLUT.Practical.IntegerLDL
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Q64.64 error accounting for the direct canonical transform.  Depth d here
means N = 2^(d+1).  The root table uses only the first quadrant recurrence.
The remaining quadrants are exact rotations. -/

namespace AdvancedEncryption.ExpLUT.Practical.ConcreteSpectral
open FixedPoint SpectralSampler
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000

def angle (d : ℕ) := Real.pi / 2 * ((2:ℝ)⁻¹ ^ d)

def exactRoot (d : ℕ) : ℂ := ⟨Real.cos (angle d), Real.sin (angle d)⟩

def half (x : ℝ) := root 64 (quantize 64 (x/2))

def primitive : ℕ → ℂ
  | 0 => Complex.I
  | d+1 => ⟨half (1 + (primitive d).re), half (1 - (primitive d).re)⟩

def power : ℕ → ℂ → ℂ
  | 0, _ => 1
  | i+1, w => LDL.times 64 (power i w) w

private theorem angle_range (d : ℕ) : 0 ≤ angle d ∧ angle d ≤ Real.pi/2 := by
  unfold angle
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))⟩

private theorem angle_step (d : ℕ) : angle (d+1) = angle d / 2 := by
  unfold angle
  rw [pow_succ]
  ring

private theorem quantized_nonneg {x : ℝ} (h : 0 ≤ x) :
    0 ≤ quantize 64 x ∧ quantize 64 x ≤ x := by
  unfold quantize decode trunc
  rw [ite_eq_left (by positivity)]
  constructor
  · have hf := Int.floor_nonneg.mpr (show 0 ≤ x * 2^64 by positivity)
    exact div_nonneg (by exact_mod_cast hf) (by positivity)
  · exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

private theorem primitive_range (d : ℕ) :
    0 ≤ (primitive d).re ∧ (primitive d).re ≤ 1 := by
  induction d with
  | zero => simp [primitive]
  | succ d ih =>
    have h := quantized_nonneg (show 0 ≤ (1+(primitive d).re)/2 by linarith [ih.1])
    exact ⟨root_nonneg _ _, (root_le _ h.1).trans
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [h.2, ih.2]⟩)⟩

private theorem half_error {x y e c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |x-y| ≤ e) (hc : 0 < c) (hl : c ≤ Real.sqrt (y/2)) :
    |half x - Real.sqrt (y/2)| ≤ LDL.ulp 64 + (LDL.ulp 64 + e/2)/c := by
  let q := quantize 64 (x/2)
  have hq : 0 ≤ q := (quantized_nonneg (by positivity)).1
  refine (abs_sub_le _ (Real.sqrt q) _).trans
    (add_le_add (root_error 64 hq) ((le_div_iff₀ hc).mpr ?_))
  calc
    _ ≤ |Real.sqrt q - Real.sqrt (y/2)| * (Real.sqrt q + Real.sqrt (y/2)) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg q]) (abs_nonneg _)
    _ = |q-y/2| := by
      rw [← abs_of_nonneg (show 0 ≤ Real.sqrt q + Real.sqrt (y/2) by positivity),
        ← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hq, Real.sq_sqrt (by positivity)]
    _ ≤ _ := by
      refine (abs_sub_le _ (x/2) _).trans (add_le_add (quantize_error 64 _) ?_)
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      gcongr

private theorem cosine_error (d : ℕ) :
    |(primitive d).re - Real.cos (angle d)| ≤ d * (3 * LDL.ulp 64) := by
  induction d with
  | zero => simp [primitive, angle]
  | succ d ih =>
    obtain ⟨p,q⟩ := angle_range d
    have t := Real.pi_pos
    have a := Real.cos_nonneg_of_mem_Icc (x := angle d) ⟨by linarith, q⟩
    rw [angle_step, Real.cos_half (by linarith) (by linarith)]
    have h := half_error (x := 1+(primitive d).re) (y := 1+Real.cos (angle d))
      (by linarith [(primitive_range d).1]) (by linarith)
      (by simpa using ih : |1+(primitive d).re - (1+Real.cos (angle d))| ≤
        d * (3 * LDL.ulp 64)) (c := 1/2) (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith))
    apply h.trans
    push_cast
    exact le_of_eq (by ring)

theorem primitive_error {d : ℕ} (hd : d ≤ 14) :
    ‖primitive d - exactRoot d‖ ≤ 1 / 50000000000000 := by
  have c := cosine_error d
  have dn : (d:ℝ) ≤ 14 := by exact_mod_cast hd
  have r : |(primitive d).re - Real.cos (angle d)| ≤ 42 * LDL.ulp 64 := by
    apply c.trans
    have : 0 ≤ LDL.ulp 64 := by unfold LDL.ulp; positivity
    nlinarith
  have i : |(primitive d).im - Real.sin (angle d)| ≤ 360449 * LDL.ulp 64 := by
    cases d with
    | zero => simp [primitive, angle, LDL.ulp]
    | succ d =>
      obtain ⟨p,q⟩ := angle_range d
      have t := Real.pi_pos
      have a : 1/16384 ≤ Real.sin (angle (d+1)) := by
        apply le_trans _ (Real.le_sin_mul (x := ((2:ℝ)⁻¹ ^ (d+1))) (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num)))
        calc
          _ = ((2:ℝ)⁻¹ ^ 14) := by norm_num
          _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      rw [angle_step, Real.sin_half_eq_sqrt p (by linarith)] at a ⊢
      have ce : |1-(primitive d).re - (1-Real.cos (angle d))| ≤ 42 * LDL.ulp 64 := by
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        apply (cosine_error d).trans
        have : 0 ≤ LDL.ulp 64 := by unfold LDL.ulp; positivity
        push_cast at dn
        nlinarith
      apply (half_error (by linarith [(primitive_range d).2])
        (by linarith [Real.cos_le_one (angle d)]) ce (by norm_num) a).trans
      exact le_of_eq (by ring)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add r i).trans
    (by norm_num [LDL.ulp]))

private theorem times_err (f : ℕ) (a b : ℂ) : ‖LDL.times f a b - a*b‖ ≤ 4 * LDL.ulp f := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [LDL.times, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [sub_sub_sub_comm, add_sub_add_comm, show 4 * LDL.ulp f =
    (LDL.ulp f + LDL.ulp f) + (LDL.ulp f + LDL.ulp f) by ring]
  exact add_le_add ((abs_sub _ _).trans (add_le_add (quantize_error f _) (quantize_error f _)))
    ((abs_add_le _ _).trans (add_le_add (quantize_error f _) (quantize_error f _)))

theorem unit_root (d : ℕ) : ‖exactRoot d‖ = 1 := by
  have h : ‖exactRoot d‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [exactRoot, sq, add_comm] using Real.sin_sq_add_cos_sq (angle d)
  nlinarith [norm_nonneg (exactRoot d)]

private theorem power_error {d i : ℕ} (hd : d ≤ 14) (hi : i ≤ 16384) :
    ‖power i (primitive d) - exactRoot d ^ i‖ ≤ i * (1 / 20000000000000) := by
  induction i with
  | zero => simp [power]
  | succ i ih =>
    have h := ih (by omega)
    have hin : (i:ℝ) ≤ 16384 := by exact_mod_cast (show i ≤ 16384 by omega)
    let a := power i (primitive d)
    let b := exactRoot d ^ i
    have hb : ‖b‖ = 1 := by simp [b, norm_pow, unit_root]
    have ha : ‖a‖ ≤ 2 := by
      have e := norm_sub_norm_le a b
      change ‖a - b‖ ≤ _ at h
      linarith
    rw [power, pow_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (a*primitive d) _).trans ?_
    refine (add_le_add (times_err 64 a (primitive d))
      (norm_sub_le_norm_sub_add_norm_sub _ (a*exactRoot d) _)).trans ?_
    change 4 * LDL.ulp 64 + (‖a*primitive d-a*exactRoot d‖ + ‖a*exactRoot d-b*exactRoot d‖) ≤ _
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, unit_root, mul_one]
    have t := mul_le_mul ha (primitive_error hd) (norm_nonneg _) (by norm_num)
    refine (add_le_add le_rfl (add_le_add t h)).trans ?_
    push_cast
    norm_num [LDL.ulp]
    linarith

/-- First quadrant powers, then an exact signed quarter turn. -/
theorem table_error {d i : ℕ} (hd : d ≤ 14) (hi : i ≤ 16384) (q : ℕ) :
    ‖Complex.I^q * power i (primitive d) - Complex.I^q * exactRoot d ^ i‖ ≤ 1/10^9 := by
  rw [← mul_sub, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  apply (power_error hd hi).trans
  have : (i:ℝ) ≤ 16384 := by exact_mod_cast hi
  linarith

variable {p : Params} (P : Profile p) (R : Fin p.n → Fin p.n → ℂ)

/-- `R` denotes the exact odd powers. The numerical hypothesis is discharged
entrywise by `table_error` for a common quadrant and table index. -/
def TableOK : Prop := ∀ j i, ‖P.roots j i - R j i‖ ≤ 1 / 10^9

def eval (v : Fin p.n → ℝ) (j : Fin p.n) := ∑ i, R j i * (v i : ℂ)

def evalErr (M : ℝ) := p.n * (2 * LDL.ulp (bits P) + (1 / 10^9) * M)

private theorem round_err (f : ℕ) (a : ℂ) : ‖LDL.roundC f a - a‖ ≤ 2 * LDL.ulp f := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (quantize_error f a.re) (quantize_error f a.im))

theorem forward_error (hr : TableOK P R) {M : ℝ} {v : Fin p.n → ℝ}
    (hv : ∀ i, |v i| ≤ M) (j : Fin p.n) :
    ‖embed P v j - eval R v j‖ ≤ evalErr P M := by
  rw [embed, eval, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin p.n, (2 * LDL.ulp (bits P) + (1 / 10^9) * M) := by
      refine Finset.sum_le_sum fun i _ =>
        (norm_sub_le_norm_sub_add_norm_sub _ (P.roots j i * (v i:ℂ)) _).trans
          (add_le_add (round_err _ _) ?_)
      rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hr j i) (hv i) (abs_nonneg _) (by positivity)
    _ = _ := by simp [evalErr, mul_add]

/-- Inverse at a fixed coefficient, isolating the error of the inverse
from all preceding errors in the spectral inputs. -/
theorem inverse_error (hr : TableOK P R) {M : ℝ} {v : Fin p.n → ℂ}
    (hv : ∀ j, ‖v j‖ ≤ M) (i : Fin p.n) :
    let z := ∑ j, LDL.times (bits P) (conj (P.roots j i)) (v j)
    let w := ∑ j, conj (R j i) * v j
    |quantize (bits P) (z.re / p.n) - w.re / p.n| ≤ 5 * LDL.ulp (bits P) + (1 / 10^9) * M := by
  intro z w
  have hn : (0:ℝ) < p.n := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have h : ‖z-w‖ ≤ p.n * (4 * LDL.ulp (bits P) + (1 / 10^9) * M) := by
    unfold z w
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin p.n, (4 * LDL.ulp (bits P) + (1 / 10^9) * M) := by
        refine Finset.sum_le_sum fun j _ =>
          (norm_sub_le_norm_sub_add_norm_sub _ (conj (P.roots j i) * v j) _).trans
            (add_le_add (times_err _ _ _) ?_)
        rw [← sub_mul, ← map_sub, norm_mul, Complex.norm_conj]
        exact mul_le_mul (hr j i) (hv j) (norm_nonneg _) (by positivity)
      _ = _ := by simp [mul_add]
  rw [show 5 * LDL.ulp (bits P) + 1 / 10^9 * M =
    LDL.ulp (bits P) + (4 * LDL.ulp (bits P) + 1 / 10^9 * M) by ring]
  refine (abs_sub_le _ (z.re / p.n) _).trans (add_le_add (quantize_error _ _) ?_)
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

/-- Absolute scalar error of each squared standard deviation. -/
theorem square_error (hf : bits P = 64) {s : ℚ} (hs : |(s:ℝ)| ≤ 2^29) :
    |square P s - (s:ℝ)^2| ≤ 1 / 10^10 := by
  rw [square, hf]
  have he := quantize_error 64 (s:ℝ)
  have hq : |quantize 64 (s:ℝ) + (s:ℝ)| ≤ 2^30 + 1 := by
    have h := abs_le.mp he
    have a := abs_le.mp hs
    apply abs_le.mpr
    constructor <;> linarith
  refine (abs_sub_le _ ((quantize 64 (s:ℝ))^2) _).trans ?_
  rw [sq_sub_sq, abs_mul]
  exact (add_le_add (quantize_error 64 _) (mul_le_mul hq he (abs_nonneg _) (by positivity))).trans
    (by norm_num)

private theorem alpha_box (hf : bits P = 64)
    {G : ℝ} (hl : 0 ≤ square P P.gadgetStd)
    (hu : square P P.gadgetStd ≤ G) (hg : G ≤ 400000000)
    (hd : 2000000000000 ≤ bottom P) :
    0 ≤ alpha P ∧ alpha P ≤ G + 80000 := by
  unfold alpha
  rw [hf]
  have hp := quantized_nonneg (mul_nonneg hl hl)
  have hd' : 0 < bottom P := by linarith
  have hq := quantized_nonneg (div_nonneg hp.1 hd'.le)
  refine ⟨add_nonneg hl hq.1, add_le_add hu (hq.2.trans ((div_le_iff₀ hd').mpr ?_))⟩
  exact hp.2.trans ((mul_le_mul (hu.trans hg) (hu.trans hg) hl (by norm_num)).trans (by linarith))

def Widths : Prop := bits P = 64 ∧ P.roundingStd = trapdoorStdDev ∧
    P.gadgetStd = (p.betaG+1:ℚ) * trapdoorStdDev

private theorem widths_box (hf : Widths P) {lo hi G : ℝ}
    (hs : |(p.sigma:ℝ)| ≤ 2^29)
    (hg : |((p.betaG:ℝ)+1) * (trapdoorStdDev:ℝ)| ≤ 2^29)
    (hlo : lo + 1 ≤ (p.sigma:ℝ)^2 - (trapdoorStdDev:ℝ)^2)
    (hhi : (p.sigma:ℝ)^2 - (trapdoorStdDev:ℝ)^2 ≤ hi - 1)
    (hgg : (((p.betaG:ℝ)+1) * (trapdoorStdDev:ℝ))^2 ≤ G - 80001)
    (hG : G ≤ 400000000) (hd : 2001000000000 ≤ lo) :
    lo ≤ base P ∧ base P ≤ hi ∧ 0 < bottom P ∧ 0 ≤ alpha P ∧ alpha P ≤ G := by
  obtain ⟨f, r, g⟩ := hf
  have s' := abs_le.mp (square_error P f hs)
  have r' := abs_le.mp (square_error P f (s := trapdoorStdDev) (by norm_num [trapdoorStdDev]))
  have g' := abs_le.mp (square_error P f (s := P.gadgetStd) (by rw [g]; push_cast; exact hg))
  have hl : lo ≤ base P := by unfold base; rw [r]; linarith
  have hu : base P ≤ hi := by unfold base; rw [r]; linarith
  have gx : (P.gadgetStd:ℝ) = ((p.betaG:ℝ)+1) * (trapdoorStdDev:ℝ) := by rw [g]; push_cast; rfl
  rw [gx] at g'
  have gl : 0 ≤ square P P.gadgetStd := by
    rw [square, f]
    exact (quantized_nonneg (sq_nonneg _)).1
  have gu : square P P.gadgetStd ≤ G-80000 := by linarith
  have hd' : 2000000000000 ≤ bottom P := by unfold bottom; linarith
  have a := alpha_box P f gl gu (by linarith) hd'
  exact ⟨hl, hu, by linarith, a.1, by linarith [a.2]⟩

open PreimageSampling

theorem small_margin (P : Profile smallNoisy) (I : Input smallNoisy) (hf : Widths P)
    (ht : ∀ j, LDL.SpectralBound (block I P j) 340) :
    Margin I P (10^10) 340 := by
  obtain ⟨lo, hi, hd, al, au⟩ := widths_box P hf (lo := 2600000000000)
    (hi := 2700000000000) (G := 22200000)
    (by norm_num [smallNoisy, small]) (by norm_num [smallNoisy, small, trapdoorStdDev])
    (by norm_num [smallNoisy, small, trapdoorStdDev]) (by norm_num [smallNoisy, small, trapdoorStdDev])
    (by norm_num [smallNoisy, small, trapdoorStdDev]) (by norm_num) (by norm_num)
  refine ⟨by norm_num, hd, al, ht, by linarith, ?_⟩
  rw [hf.1]
  change LDL.Ready 126 21 64 _ _ _
  unfold LDL.Ready LDL.inputError LDL.error LDL.localError LDL.sizeLimit LDL.ulp
  push_cast
  linarith

theorem calendar_margin (P : Profile calendar) (I : Input calendar) (hf : Widths P)
    (ht : ∀ j, LDL.SpectralBound (block I P j) 21000) :
    Margin I P (10^15) 21000 := by
  obtain ⟨lo, hi, hd, al, au⟩ := widths_box P hf (lo := 160000000000000000)
    (hi := 162000000000000000) (G := 353000000)
    (by norm_num [calendar]) (by norm_num [calendar, trapdoorStdDev])
    (by norm_num [calendar, trapdoorStdDev]) (by norm_num [calendar, trapdoorStdDev])
    (by norm_num [calendar, trapdoorStdDev]) (by norm_num) (by norm_num)
  refine ⟨by norm_num, hd, al, ht, by linarith, ?_⟩
  rw [hf.1]
  change LDL.Ready 265 30 64 _ _ _
  unfold LDL.Ready LDL.inputError LDL.error LDL.localError LDL.sizeLimit LDL.ulp
  push_cast
  linarith

/-- Bounds for the stored factors of the executable integer recursion,
including the square-root pass. The input is a decoded assembly with the
same entrywise certificate as `LDL.assemble_near`. -/
theorem factor_range {n k : ℕ} (A : IntegerLDL.Mat n)
    {T : Fin k → LDL.Vec n} {b α γ s : ℝ}
    (ha : LDL.Herm (IntegerLDL.matrix 64 A))
    (hn : LDL.Near (IntegerLDL.matrix 64 A) (LDL.covariance b α T) (LDL.inputError k 64 α))
    (hα : 0 ≤ α) (hg : 10^10 ≤ γ) (hb : b ≤ 162000000000000000)
    (hs : LDL.SpectralBound T s) (hm : γ ≤ b - α*s^2) (hf : LDL.Ready n k 64 γ b α) :
    let F := IntegerLDL.factor 64 A
    (∀ i, 0 < F.D i ∧ F.D i < 2^128) ∧
    (∀ i j, ‖IntegerLDL.read 64 (F.L i j)‖ ≤ 10^8) ∧
    (∀ i j, ‖IntegerLDL.read 64 (IntegerLDL.scaled 64 F i j)‖ < 2^64) := by
  intro F
  have he : 0 ≤ LDL.inputError k 64 α := by unfold LDL.inputError LDL.ulp; positivity
  have hw : LDL.Window (IntegerLDL.matrix 64 A)
      (γ - n * LDL.inputError k 64 α) (b + n * LDL.inputError k 64 α) := by
    intro x
    have h := abs_le.mp (hn.form_bound he x)
    have w := LDL.covariance_window hα hs hm x
    constructor <;> linarith
  have hg' : 0 < γ/2 := by linarith
  have hgb : γ ≤ b := by linarith [mul_nonneg hα (sq_nonneg s)]
  have hb' : 0 ≤ b + γ/2 := by linarith
  unfold LDL.Ready at hf
  have hc := LDL.elimination 64 hg' hb' ha hw (by linarith) (by linarith)
  rw [← IntegerLDL.factor_eq] at hc
  have d (i : Fin n) : γ/2 ≤ decode 64 (F.D i) ∧ decode 64 (F.D i) ≤ b+γ/2 := hc.1 i
  have dz (i : Fin n) : 0 < F.D i ∧ F.D i < 2^128 := by
    have h := d i
    unfold decode at h
    have a : (0:ℝ) < (F.D i:ℝ) := by linarith [h.1]
    have u : (F.D i:ℝ) < 2^128 := by linarith [h.2]
    exact ⟨by exact_mod_cast a, by exact_mod_cast u⟩
  have l (i j : Fin n) : ‖IntegerLDL.read 64 (F.L i j)‖ ≤ 10^8 := by
    apply (hc.2.1 i j).trans
    unfold LDL.sizeLimit
    rw [← le_sub_iff_add_le, div_le_iff₀ hg']
    linarith
  refine ⟨dz, l, fun i j => ?_⟩
  rw [IntegerLDL.scaled_eq _ _ _ _ (dz i).1.le]
  let x := IntegerLDL.read 64 (F.L i j)
  let y := root 64 (decode 64 (F.D i))
  have hy : y ≤ 10^9 := (root_le _ (hg'.le.trans (d i).1)).trans
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [(d i).2]⟩)
  have t : ‖x * (y:ℂ)‖ ≤ 10^8 * 10^9 := by
    rw [norm_mul, Complex.norm_of_nonneg (root_nonneg _ _)]
    exact mul_le_mul (l i j) hy (root_nonneg _ _) (by norm_num)
  apply (norm_le_norm_sub_add _ (x * (y:ℂ))).trans_lt
  exact (add_le_add (round_err _ _) t).trans_lt (by norm_num [LDL.ulp])

/-- All three widths are quantized before squaring. The last division is
well conditioned in the parameter box certified by both profile checks. -/
theorem scalar_error (hf : bits P = 64)
    (hs : |(p.sigma:ℝ)| ≤ 2^29) (hr : |(P.roundingStd:ℝ)| ≤ 2^29)
    (hg : |(P.gadgetStd:ℝ)| ≤ 20000) (hd : 2000000000000 ≤ bottom P) :
    let b := (p.sigma:ℝ)^2 - (P.roundingStd:ℝ)^2
    let g := (P.gadgetStd:ℝ)^2
    |base P - b| ≤ 2/10^10 ∧ |alpha P - (g + g*g/(b-g))| ≤ 2/10^10 := by
  intro b g
  let G := square P P.gadgetStd
  let d := bottom P
  let N := quantize 64 (G*G)
  have hb : |base P - b| ≤ 2/10^10 := by
    unfold base b
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (square_error P hf hs)
      (square_error P hf hr)).trans (by norm_num))
  have he : |G - g| ≤ 1/10^10 := square_error P hf (by linarith)
  have hD : |d - (b-g)| ≤ 3/10^10 := by
    change |base P - G - (b-g)| ≤ _
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hb he).trans (by norm_num))
  have hdp : 2000000000000 ≤ d := hd
  have hbot : 1000000000000 ≤ b-g := by linarith [(abs_le.mp hD).2]
  have g0 : 0 ≤ g := sq_nonneg _
  have g1 : g ≤ 400000000 := by
    unfold g
    nlinarith [sq_abs (P.gadgetStd:ℝ), abs_nonneg (P.gadgetStd:ℝ)]
  have e : |G+g| ≤ 10^9 := by
    obtain ⟨l,u⟩ := abs_le.mp he
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have eN : |N-g*g| ≤ 1 := by
    refine (abs_sub_le _ (G*G) _).trans ((add_le_add (quantize_error 64 _) ?_).trans
      (show (2:ℝ)⁻¹^64 + 10^9*(1/10^10) ≤ 1 by norm_num))
    rw [← sq, ← sq, sq_sub_sq, abs_mul]
    exact mul_le_mul e he (abs_nonneg _) (by positivity)
  let q := g*g/(b-g)
  have qabs : |q| ≤ 200000 := by
    unfold q
    rw [abs_of_nonneg (div_nonneg (mul_nonneg g0 g0) (by linarith)), div_le_iff₀ (by linarith)]
    exact (mul_le_mul g1 g1 g0 (by positivity)).trans (by linarith)
  have hdiv : |N/d - q| ≤ 1/10^11 := by
    have dp : 0 < d := by linarith
    have eq : N-q*d = N-g*g - q*(d-(b-g)) := by
      have t : q*(b-g) = g*g := div_mul_cancel₀ _ (by linarith)
      linear_combination -t
    rw [div_sub' dp.ne', mul_comm d q, eq, abs_div, abs_of_pos dp, div_le_iff₀ dp]
    refine (abs_sub _ _).trans ((add_le_add eN ?_).trans
      (show 1 + 200000*(3/10^10) ≤ 1/10^11*d by linarith))
    rw [abs_mul]
    exact mul_le_mul qabs hD (abs_nonneg _) (by positivity)
  refine ⟨hb, ?_⟩
  unfold alpha
  simp only [hf]
  change |G + quantize 64 (N/d) - (g + q)| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add he ((abs_sub_le _ (N/d) _).trans
    (add_le_add (quantize_error 64 _) hdiv))).trans (by norm_num))

/-- Model discrepancy before LDL. The error terms in b and α are
separate from pointwise trapdoor evaluation error. -/
def modelError (k : ℕ) (α db da M e : ℝ) :=
  db + (k * (e * (2*M+e)) * |α| + k * (M * M) * da)

theorem model_near {m k : ℕ} {T V : Fin k → LDL.Vec m} {b α b₀ α₀ M e db da : ℝ}
    (hb : |b-b₀| ≤ db) (ha : |α-α₀| ≤ da)
    (hv : ∀ i j, ‖V i j‖ ≤ M) (ht : ∀ i j, ‖T i j - V i j‖ ≤ e) :
    LDL.Near (LDL.covariance b α T) (LDL.covariance b₀ α₀ V)
      (modelError k α db da M e) := by
  intro i j
  let g (X : Fin k → LDL.Vec m) := ∑ t, X t i * conj (X t j)
  have h : ‖g T - g V‖ ≤ k * (e * (2*M+e)) := by
    unfold g
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin k, e * (2*M+e) := by
        refine Finset.sum_le_sum fun t _ =>
          (norm_sub_le_norm_sub_add_norm_sub _ (V t i * conj (T t j)) _).trans ?_
        rw [← sub_mul, ← mul_sub, ← map_sub, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        have hT := (norm_le_norm_sub_add (T t j) (V t j)).trans
          (add_le_add (ht t j) (hv t j))
        refine (add_le_add (mul_le_mul (ht t i) hT (norm_nonneg _) ((norm_nonneg _).trans (ht t i)))
          (mul_le_mul (hv t i) (ht t j) (norm_nonneg _) ((norm_nonneg _).trans (hv t i)))).trans ?_
        exact le_of_eq (by ring)
      _ = _ := by simp
  have v : ‖g V‖ ≤ k * (M*M) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin k, M*M := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hv t i) (hv t j) (norm_nonneg _) ((norm_nonneg _).trans (hv t i))
      _ = _ := by simp
  unfold LDL.covariance modelError
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hb
    · simpa using (abs_nonneg _).trans hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g V * (α:ℂ)) _).trans ?_
  change ‖g T * (α:ℂ) - g V * (α:ℂ)‖ + ‖g V * (α:ℂ) - g V * (α₀:ℂ)‖ ≤ _
  rw [← sub_mul, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right h (abs_nonneg _))
    (mul_le_mul v ha (abs_nonneg _) ((norm_nonneg _).trans v))

theorem exact_model (I : Input p) (j : Fin p.n) {γ s b₀ α₀ M L db da : ℝ}
    (h : Margin I P γ s) (hr : TableOK P R)
    (hb : |base P - b₀| ≤ db) (ha : |alpha P - α₀| ≤ da)
    (hl : ∀ i k t, |((I.T i k t).valMinAbs:ℝ)| ≤ L)
    (hv : ∀ i k, ‖eval R (fun t => ((I.T i k t).valMinAbs:ℝ)) j‖ ≤ M) :
    let V := fun k i => eval R (fun t => ((I.T i k t).valMinAbs:ℝ)) j
    LDL.Near (LDL.gram (bits P) (offline I P j)) (LDL.covariance b₀ α₀ V)
      (LDL.totalError p.mBar p.tau (bits P) γ (base P) (alpha P) +
        modelError p.tau (alpha P) db da M (evalErr P L)) := by
  intro V i a
  have ht : ∀ k b, ‖block I P j k b - V k b‖ ≤ evalErr P L :=
    fun k b => forward_error P R hr (hl b k) j
  have n := model_near hb ha (fun k b => hv b k) ht
  have u := (LDL.trapdoor (bits P) h.coeff h.pos (h.bound j) h.gap h.precision).2.2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (LDL.covariance (base P) (alpha P)
    (block I P j) i a) _).trans (add_le_add (le_trans ?_ u) (n i a))
  refine Real.le_sqrt_of_sq_le ?_
  let E (i a : Fin p.mBar) := ‖LDL.gram (bits P) (offline I P j) i a -
    LDL.covariance (base P) (alpha P) (block I P j) i a‖ ^ 2
  have pos (i a : Fin p.mBar) : 0 ≤ E i a := sq_nonneg _
  exact (Finset.single_le_sum (f := E i) (fun z _ => pos i z)
    (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun z => ∑ w, E z w)
      (fun z _ => Finset.sum_nonneg fun w _ => pos z w) (Finset.mem_univ i))

end
end AdvancedEncryption.ExpLUT.Practical.ConcreteSpectral

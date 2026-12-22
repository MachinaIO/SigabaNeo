module

public import PE.ExpLUT.Practical.FixedPoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
Rounded Hermitian elimination in decoded fixed-point units. The analysis
charges a local backward error to the matrix *before* eliminating a pivot.
The resulting nearby matrix splits exactly as a rank-one term and a
padded smaller problem. Testing on the kernel of that term propagates
the lower spectral bound. Testing on the coordinate subspace propagates
the upper bound. No factorization oracle or output test is used.
-/
@[expose] public section

namespace AdvancedEncryption.ExpLUT.Practical.LDL
open scoped ComplexConjugate
open FixedPoint
noncomputable section
set_option maxHeartbeats 800000
abbrev Mat (n : ℕ) := Fin n → Fin n → ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ
variable {n : ℕ}

def energy (x : Vec n) := ∑ i, ‖x i‖ ^ 2

def form (A : Mat n) (x : Vec n) : ℝ :=
  (∑ i, ∑ j, conj (x i) * A i j * x j).re

def Herm (A : Mat n) := ∀ i j, A i j = conj (A j i)

def Window (A : Mat n) (g b : ℝ) := ∀ x,
  g * energy x ≤ form A x ∧ form A x ≤ b * energy x

def Near (A B : Mat n) (e : ℝ) := ∀ i j, ‖A i j - B i j‖ ≤ e

def frobenius (A B : Mat n) := Real.sqrt (∑ i, ∑ j, ‖A i j - B i j‖ ^ 2)

theorem Near.frob {A B : Mat n} {e : ℝ} (h : Near A B e) (he : 0 ≤ e) :
    frobenius A B ≤ n * e := by
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, e ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h i j) _
    _ = _ := by simp; ring

theorem Near.form_bound {A B : Mat n} {e : ℝ} (h : Near A B e) (he : 0 ≤ e)
    (x : Vec n) : |form A x - form B x| ≤ n * e * energy x := by
  unfold form
  rw [← Complex.sub_re]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i, ∑ j, ‖x i‖ * e * ‖x j‖ := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      gcongr
      exact h i j
    _ = e * (∑ i, ‖x i‖)^2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ _ := by
      have hp := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun i => ‖x i‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hp
      rw [mul_comm (n:ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hp he

def rankOne (l : Vec n) (d : ℝ) : Mat n := fun i j => l i * d * conj (l j)

def pad (A : Mat n) : Mat (n+1) :=
  Fin.cons (fun _ => 0) fun i => Fin.cons 0 (A i)

def join (l : Vec (n+1)) (d : ℝ) (S : Mat n) : Mat (n+1) := rankOne l d + pad S

private theorem rankForm (l : Vec n) (d : ℝ) (x : Vec n) :
    form (rankOne l d) x = d * ‖∑ i, conj (l i) * x i‖ ^ 2 := by
  let t := ∑ i, conj (l i) * x i
  have eq : (∑ i, ∑ j, conj (x i) * rankOne l d i j * x j) =
      (d:ℂ) * (t * conj t) := by
    unfold t rankOne
    rw [map_sum, mul_comm (∑ i, _), ← mul_assoc, Finset.mul_sum (a := (d:ℂ)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, map_mul, starRingEnd_self_apply]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [form, eq, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private theorem joinForm (l : Vec (n+1)) (d : ℝ) (S : Mat n) (z : ℂ) (x : Vec n) :
    form (join l d S) (Fin.cons z x) =
    d * ‖conj (l 0) * z + ∑ i, conj (l i.succ) * x i‖ ^ 2 + form S x := by
  have split : form (join l d S) (Fin.cons z x) =
      form (rankOne l d) (Fin.cons z x) + form (pad S) (Fin.cons z x) := by
    simp only [form, join, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib,
      Complex.add_re]
  rw [split, rankForm, Fin.sum_univ_succ]
  simp [form, pad, Fin.sum_univ_succ]

private theorem descend {A : Mat (n+1)} {l : Vec (n+1)} {S : Mat n} {d g b e : ℝ}
    (h : Window A g b) (hl : l 0 = 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hn : Near (join l d S) A e) (hg : 0 ≤ g - (n+1:ℕ) * e) :
    Window S (g - (n+1:ℕ) * e) (b + (n+1:ℕ) * e) := by
  intro x
  let z := - ∑ i, conj (l i.succ) * x i
  have aux (t : ℂ) := abs_le.mp (hn.form_bound he (Fin.cons t x))
  have en (t : ℂ) : energy (Fin.cons t x) = ‖t‖^2 + energy x := by
    simp [energy, Fin.sum_univ_succ]
  constructor
  · have f := (aux z).1
    have a := (h (Fin.cons z x)).1
    rw [joinForm, hl, map_one, one_mul, show z + _ = 0 from neg_add_cancel _,
      norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at f
    rw [en] at a f
    linarith [mul_nonneg hg (sq_nonneg ‖z‖)]
  · have f := (aux 0).2
    have a := (h (Fin.cons 0 x)).2
    rw [joinForm] at f
    rw [en, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at a f
    linarith [mul_nonneg hd (sq_nonneg ‖conj (l 0) * 0 + ∑ i, conj (l i.succ) * x i‖)]

private theorem pivotBounds {A : Mat (n+1)} {g b : ℝ} (h : Window A g b) :
    g ≤ (A 0 0).re ∧ (A 0 0).re ≤ b := by
  simpa [energy, form, Fin.sum_univ_succ] using h (Fin.cons 1 (fun _ => 0))

private theorem columnBound {A : Mat (n+1)} {g b : ℝ} (h : Window A g b)
    (ha : Herm A) (hg : 0 ≤ g) (i : Fin n) : ‖A i.succ 0‖ ≤ 2*b := by
  have aux (t : ℂ) (ht : ‖t‖ = 1) :
      0 ≤ (conj t * A 0 0 * t + conj t * conj (A i.succ 0) +
        (A i.succ 0 * t + A i.succ i.succ)).re ∧
      (conj t * A 0 0 * t + conj t * conj (A i.succ 0) +
        (A i.succ 0 * t + A i.succ i.succ)).re ≤ b * 2 := by
    have a := h (Fin.cons t (fun j => if i = j then 1 else 0))
    simp [form, energy, Fin.sum_univ_succ, ht, ha 0 i.succ, ite_mul, mul_ite,
      apply_ite (fun z : ℂ => ‖z‖), Finset.sum_add_distrib, ite_pow] at a
    simp [Complex.mul_re, Complex.mul_im] at a ⊢
    exact ⟨by linarith [a.1], by linarith [a.2]⟩
  have u := aux 1 (by simp)
  have v := aux (-1) (by simp)
  have w := aux Complex.I (by simp)
  have y := aux (-Complex.I) (by simp)
  simp [Complex.mul_re, Complex.mul_im] at u v w y
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  exact add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

def ulp (f : ℕ) : ℝ := (2:ℝ)⁻¹ ^ f

private theorem up (f : ℕ) : 0 ≤ ulp f := by unfold ulp; positivity

private theorem small (f : ℕ) : ulp f ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

def roundC (f : ℕ) (a : ℂ) : ℂ := ⟨quantize f a.re, quantize f a.im⟩

def times (f : ℕ) (a b : ℂ) : ℂ :=
  ⟨quantize f (a.re * b.re) - quantize f (a.im * b.im),
   quantize f (a.re * b.im) + quantize f (a.im * b.re)⟩

private theorem roundErr (f : ℕ) (a : ℂ) : ‖roundC f a - a‖ ≤ 2 * ulp f := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (quantize_error f a.re) (quantize_error f a.im))

private theorem timesErr (f : ℕ) (a b : ℂ) : ‖times f a b - a*b‖ ≤ 4 * ulp f := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [times, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [sub_sub_sub_comm, add_sub_add_comm, show 4 * ulp f =
    (ulp f + ulp f) + (ulp f + ulp f) by ring]
  exact add_le_add ((abs_sub _ _).trans (add_le_add (quantize_error f _) (quantize_error f _)))
    ((abs_add_le _ _).trans (add_le_add (quantize_error f _) (quantize_error f _)))

def pivot (A : Mat (n+1)) := (A 0 0).re

def column (f : ℕ) (A : Mat (n+1)) : Vec (n+1) :=
  Fin.cons 1 fun i => roundC f (A i.succ 0 / (pivot A : ℂ))

def update (f : ℕ) (d : ℝ) (x y : ℂ) := times f (roundC f (x * d)) (conj y)

/-- Store the lower triangle, project the diagonal to the real axis. -/
def mirror (M : Mat n) : Mat n := fun i j =>
  if i = j then ((M i j).re : ℂ) else if j < i then M i j else conj (M j i)

def trailing (f : ℕ) (A : Mat (n+1)) : Mat n :=
  mirror fun i j => A i.succ j.succ -
    update f (pivot A) (column f A i.succ) (column f A j.succ)

private theorem mirrorHerm (M : Mat n) : Herm (mirror M) := by
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · simp [mirror, h, h.ne, h.ne', h.not_gt]
  · simp [mirror, h]
  · simp [mirror, h, h.ne, h.ne', h.not_gt]

private theorem realDiag {A : Mat n} (ha : Herm A) (i : Fin n) :
    ((A i i).re : ℂ) = A i i := by
  have e := congrArg Complex.im (ha i i)
  simp at e
  apply Complex.ext <;> simp
  linarith

private theorem mirrorNear {M V : Mat n} (hv : Herm V) {e : ℝ} (h : Near M V e) :
    Near (mirror M) V e := by
  intro i j
  unfold mirror
  split
  · subst j
    rw [← realDiag hv i, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h i i)
  · split
    · exact h i j
    · rw [hv, ← map_sub, Complex.norm_conj]
      exact h j i

private theorem updateErr (f : ℕ) (d : ℝ) (x y : ℂ) {K : ℝ} (hy : ‖y‖ ≤ K) :
    ‖update f d x y - x * d * conj y‖ ≤ (4 + 2*K) * ulp f := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (roundC f (x*d) * conj y) _).trans ?_
  rw [← sub_mul, norm_mul, Complex.norm_conj]
  have h := mul_le_mul (roundErr f (x*d)) hy (norm_nonneg y) (by have := up f; positivity)
  exact (add_le_add (timesErr f _ _) h).trans (by apply le_of_eq; ring)

def localError (f : ℕ) (B K : ℝ) := (2*B + (4 + 2*K)) * ulp f

private theorem localBound (f : ℕ) {A : Mat (n+1)} (ha : Herm A) {K B : ℝ}
    (hd : 0 < pivot A) (hb : pivot A ≤ B) (hk : 1 ≤ K)
    (hl : ∀ i, ‖column f A i‖ ≤ K) :
    Near (join (column f A) (pivot A) (trailing f A)) A (localError f B K) := by
  have u := up f
  have low : 2 * ulp f * B ≤ localError f B K := by
    unfold localError
    nlinarith
  have high : (4 + 2*K) * ulp f ≤ localError f B K :=
    mul_le_mul_of_nonneg_right (by linarith) u
  have h0 : (pivot A : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have col (i : Fin n) : ‖column f A i.succ * (pivot A : ℂ) - A i.succ 0‖ ≤ localError f B K := by
    let y := A i.succ 0 / (pivot A : ℂ)
    have eq : column f A i.succ * (pivot A : ℂ) - A i.succ 0 =
        (roundC f y - y) * (pivot A : ℂ) := by
      simp [column, y, sub_mul, div_mul_cancel₀ _ h0]
    rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    exact (mul_le_mul (roundErr f y) hb hd.le (by positivity)).trans low
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · have h : (pivot A : ℂ) = A 0 0 := realDiag ha _
    simp only [join, Pi.add_apply, rankOne, pad, column, Fin.cons_zero, map_one, one_mul,
      mul_one, h, add_zero, sub_self, norm_zero]
    exact (by have := hd.trans_le hb; positivity : (0:ℝ) ≤ 2 * ulp f * B).trans low
  · rename_i j
    simp only [join, Pi.add_apply, rankOne, pad, show column f A 0 = 1 by simp [column],
      Fin.cons_zero, one_mul, add_zero]
    rw [ha 0 j.succ, mul_comm, ← Complex.conj_ofReal (pivot A), ← map_mul, ← map_sub,
      Complex.norm_conj]
    exact col j
  · rename_i i
    simpa [join, rankOne, pad, column] using col i
  · rename_i i j
    let V : Mat n := fun i j => A i.succ j.succ -
      rankOne (column f A) (pivot A) i.succ j.succ
    have hv : Herm V := by
      intro a b
      simp only [V, rankOne, map_sub, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      rw [ha a.succ b.succ]
      ring
    have h : Near (trailing f A) V (localError f B K) := by
      apply mirrorNear hv
      intro a b
      simp only [V, rankOne, sub_sub_sub_cancel_left, norm_sub_rev
        (_ * _ * _) (update _ _ _ _)]
      exact (updateErr f _ _ _ (hl _)).trans high
    convert h i j using 2
    simp [V, join, pad]
    ring

structure Factors (n : ℕ) where
  D : Fin n → ℝ
  L : Fin n → Vec n

/-- L is stored by columns. -/
def prepend (l : Vec (n+1)) (d : ℝ) (F : Factors n) : Factors (n+1) where
  D := Fin.cons d F.D
  L := Fin.cons l (fun i => Fin.cons 0 (F.L i))

def factor (f : ℕ) : {m : ℕ} → Mat m → Factors m
  | 0, _ => ⟨Fin.elim0, Fin.elim0⟩
  | _+1, A => prepend (column f A) (pivot A) (factor f (trailing f A))

def product (F : Factors n) : Mat n :=
  fun i j => ∑ k, rankOne (F.L k) (F.D k) i j

private theorem product_prepend (l : Vec (n+1)) (d : ℝ) (F : Factors n) :
    product (prepend l d F) = join l d (product F) := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [product, prepend, Fin.sum_univ_succ, join, rankOne, pad]

def sizeLimit (g B : ℝ) := 2*B/g + 2

def error (f : ℕ) (g B : ℝ) := localError f B (sizeLimit g B)

private theorem Near.join_tail {A S : Mat n} {e : ℝ} (h : Near A S e)
    (he : 0 ≤ e) (l : Vec (n+1)) (d : ℝ) : Near (join l d A) (join l d S) e := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [join, pad, he, h _ _]

private theorem Near.compose {A B C : Mat n} {e t : ℝ} (h : Near A B e) (k : Near B C t) :
    Near A C (e+t) := fun i j =>
  (norm_sub_le_norm_sub_add_norm_sub _ (B i j) _).trans (add_le_add (h i j) (k i j))

private theorem error_pos (f : ℕ) {g B : ℝ} (hg : 0 < g) (hb : 0 ≤ B) :
    0 ≤ error f g B := by
  unfold error localError sizeLimit ulp
  positivity

/-- Simultaneous induction with a reserve for all remaining columns. -/
theorem elimination (f : ℕ) {A : Mat n} {g B a b : ℝ}
    (hg : 0 < g) (hb : 0 ≤ B) (ha : Herm A) (hw : Window A a b)
    (lo : g + n^2 * error f g B ≤ a) (hi : b + n^2 * error f g B ≤ B) :
    (∀ i, g ≤ (factor f A).D i ∧ (factor f A).D i ≤ B) ∧
    (∀ k i, ‖(factor f A).L k i‖ ≤ sizeLimit g B) ∧
    Near (product (factor f A)) A (n * error f g B) := by
  induction n generalizing a b with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let e := error f g B
    have he : 0 ≤ e := error_pos f hg hb
    have he' := mul_nonneg (sq_nonneg ((n+1:ℕ):ℝ)) he
    have hag : g ≤ a := by unfold e at he'; linarith
    have hbb : b ≤ B := by unfold e at he'; linarith
    have hd := hag.trans (pivotBounds hw).1
    have hd' := (pivotBounds hw).2.trans hbb
    have hp : 0 < pivot A := hg.trans_le hd
    have hk : 1 ≤ sizeLimit g B := by
      unfold sizeLimit
      linarith [div_nonneg (show 0 ≤ 2*B by positivity) hg.le]
    have hl : ∀ i, ‖column f A i‖ ≤ sizeLimit g B := by
      intro i
      cases i using Fin.cases with
      | zero => simpa [column] using hk
      | succ i =>
        let v := A i.succ 0 / (pivot A : ℂ)
        have h1 : ‖v‖ ≤ 2*B/g := by
          unfold v
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
          exact div_le_div₀ (by positivity) ((columnBound hw ha (hg.le.trans hag) i).trans
            (by linarith)) hg hd
        have h2 := norm_le_norm_sub_add (roundC f v) v
        simp only [column, Fin.cons_succ]
        change ‖roundC f v‖ ≤ 2*B/g + 2
        linarith [roundErr f v, small f]
    have hn := localBound f ha hp hd' hk hl
    change Near _ _ e at hn
    have loss : (n:ℝ)^2 * e + ((n+1:ℕ):ℝ) * e ≤ ((n+1:ℕ):ℝ)^2 * e := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) he]
    change g + _ * e ≤ a at lo
    change b + _ * e ≤ B at hi
    have lower : g + (n:ℝ)^2 * e ≤ a - ((n+1:ℕ):ℝ) * e := by linarith
    have upper : b + ((n+1:ℕ):ℝ) * e + (n:ℝ)^2 * e ≤ B := by linarith
    have hw' := descend hw (by simp [column]) hp.le he hn
      (by linarith [mul_nonneg (sq_nonneg (n:ℝ)) he])
    obtain ⟨piv, cols, res⟩ := ih (A := trailing f A) (mirrorHerm _) hw' lower upper
    rw [factor]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases
      · simpa [prepend, pivot] using And.intro hd hd'
      · simpa [prepend] using piv _
    · intro k i
      cases k using Fin.cases with
      | zero => simpa [prepend] using hl i
      | succ k =>
        cases i using Fin.cases with
        | zero => simp [prepend]; linarith
        | succ i => simpa [prepend] using cols k i
    · rw [product_prepend, Nat.cast_succ, add_mul, one_mul]
      exact (res.join_tail (mul_nonneg (Nat.cast_nonneg _) he) _ _).compose hn

/-- A single square-root pass after elimination, including the fixed-point
multiplication of each column by its rounded root. -/
def scaled (f : ℕ) (d : ℝ) (x : ℂ) := roundC f (x * root f d)

def gram (f : ℕ) (F : Factors n) : Mat n := fun i j =>
  ∑ k, scaled f (F.D k) (F.L k i) * conj (scaled f (F.D k) (F.L k j))

private theorem scaledErr (f : ℕ) {d K : ℝ} (hd : 0 ≤ d) {x : ℂ} (hx : ‖x‖ ≤ K) :
    ‖scaled f d x - x * Real.sqrt d‖ ≤ (2+K)*ulp f := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x * root f d) _).trans ?_
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, add_mul]
  exact add_le_add (roundErr f _) (mul_le_mul hx (root_error f hd) (abs_nonneg _) ((norm_nonneg _).trans hx))

def rootError (f : ℕ) (B K : ℝ) :=
  (2+K)*ulp f * (2 * (K * Real.sqrt B) + (2+K))

private theorem gramErr (f : ℕ) {d K B : ℝ} (hd : 0 ≤ d) (hb : d ≤ B) {x y : ℂ}
    (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) :
    ‖scaled f d x * conj (scaled f d y) - x * d * conj y‖ ≤ rootError f B K := by
  have hk := (norm_nonneg _).trans hx
  have u := up f
  have aux (a : ℂ) (h : ‖a‖ ≤ K) : ‖a * Real.sqrt d‖ ≤ K * Real.sqrt B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul h (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) hk
  have sy : ‖scaled f d y‖ ≤ K * Real.sqrt B + (2+K) := by
    have h := norm_le_norm_sub_add (scaled f d y) (y * Real.sqrt d)
    nlinarith [scaledErr f hd hy, aux y hy, small f]
  have eq : x * (d:ℂ) * conj y = x * Real.sqrt d * conj (y * Real.sqrt d) := by
    rw [map_mul, Complex.conj_ofReal]
    have e : ((Real.sqrt d : ℝ):ℂ)^2 = d := by exact_mod_cast Real.sq_sqrt hd
    linear_combination -x * conj y * e
  rw [eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x * Real.sqrt d * conj (scaled f d y)) _).trans ?_
  rw [← sub_mul, ← mul_sub, ← map_sub, norm_mul, norm_mul _ (conj _),
    Complex.norm_conj, Complex.norm_conj]
  refine (add_le_add (mul_le_mul (scaledErr f hd hx) sy (norm_nonneg _) (by positivity))
    (mul_le_mul (aux _ hx) (scaledErr f hd hy) (norm_nonneg _) (by positivity))).trans ?_
  unfold rootError
  apply le_of_eq
  ring

private theorem gramNear (f : ℕ) {F : Factors n} {g B K : ℝ} (hg : 0 ≤ g)
    (hd : ∀ i, g ≤ F.D i ∧ F.D i ≤ B) (hl : ∀ k i, ‖F.L k i‖ ≤ K) :
    Near (gram f F) (product F) (n * rootError f B K) := by
  intro i j
  rw [gram, product, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin n, rootError f B K := Finset.sum_le_sum fun k _ =>
      gramErr f (hg.trans (hd k).1) (hd k).2 (hl k i) (hl k j)
    _ = _ := by simp

def residual (n f : ℕ) (γ b : ℝ) : ℝ :=
  let g := γ/2
  let B := b+g
  n * (n * rootError f B (sizeLimit g B) + n * error f g B)

def Precise (n f : ℕ) (γ b : ℝ) := n^2 * error f (γ/2) (b+γ/2) ≤ γ/2

open Filter Topology in
theorem sufficient_precision (n : ℕ) {γ : ℝ} (b : ℝ) (hg : 0 < γ) :
    ∀ᶠ f in atTop, Precise n f γ b := by
  have ht : Tendsto ulp atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h : Tendsto (fun f => (n:ℝ)^2 * error f (γ/2) (b+γ/2)) atTop (𝓝 0) := by
    unfold error localError
    simpa using (ht.const_mul (2*(b+γ/2) + (4+2*sizeLimit (γ/2) (b+γ/2)))).const_mul ((n:ℝ)^2)
  exact h.eventually (ge_mem_nhds (by positivity : (0:ℝ) < γ/2))

theorem certified (f : ℕ) {A : Mat n} {γ b : ℝ} (hg : 0 < γ) (hb : 0 ≤ b)
    (ha : Herm A) (hw : Window A γ b) (hf : Precise n f γ b) :
    (∀ i, γ/2 ≤ (factor f A).D i) ∧
    frobenius (product (factor f A)) A ≤ n * (n * error f (γ/2) (b+γ/2)) ∧
    frobenius (gram f (factor f A)) A ≤ residual n f γ b := by
  have g : 0 < γ/2 := by positivity
  have b' : 0 ≤ b+γ/2 := by positivity
  unfold Precise at hf
  obtain ⟨hd, hl, h⟩ := elimination f g b' ha hw (by linarith) (by linarith)
  have err := error_pos f g b'
  refine ⟨fun i => (hd i).1, h.frob (by positivity), ?_⟩
  apply ((gramNear f g.le hd hl).compose h).frob
  unfold rootError sizeLimit ulp
  positivity

variable {k : ℕ}

/-- T stores the columns of one spectral block, already in decoded units.
Here b = s²-r² and α is the coefficient after eliminating the bottom block. -/
def covariance (b α : ℝ) (T : Fin k → Vec n) : Mat n := fun i j =>
  (if i = j then (b:ℂ) else 0) - (∑ h, T h i * conj (T h j)) * α

def assemble (f : ℕ) (b α : ℝ) (T : Fin k → Vec n) : Mat n :=
  mirror fun i j => (if i = j then (b:ℂ) else 0) -
    roundC f ((∑ h, times f (T h i) (conj (T h j))) * α)

/-- The variational singular value bound for the adjoint of T. -/
def SpectralBound (T : Fin k → Vec n) (s₁ : ℝ) := ∀ x : Vec n,
  (∑ h, ‖∑ i, conj (T h i) * x i‖ ^ 2) ≤ s₁^2 * energy x

theorem covariance_herm (b α : ℝ) (T : Fin k → Vec n) : Herm (covariance b α T) := by
  intro i j
  simp only [covariance, map_sub, map_mul, map_sum, Complex.conj_ofReal,
    starRingEnd_self_apply]
  rw [show (∑ h, conj (T h j) * T h i) = ∑ h, T h i * conj (T h j) from
    Finset.sum_congr rfl fun h _ => mul_comm _ _]
  by_cases e : i = j <;> simp [e, Ne.symm]

theorem covariance_form (b α : ℝ) (T : Fin k → Vec n) (x : Vec n) :
    form (covariance b α T) x = b * energy x - α * ∑ h, ‖∑ i, conj (T h i) * x i‖ ^ 2 := by
  have diag : (∑ i, ∑ j, conj (x i) * (if i = j then (b:ℂ) else 0) * x j).re =
      b * energy x := by
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Complex.re_sum, energy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show conj (x i) * (b:ℂ) * x i = (b:ℂ) * (x i * conj (x i)) by ring,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have eq (i j : Fin n) : (∑ h, T h i * conj (T h j)) * (α:ℂ) =
      ∑ h, rankOne (T h) α i j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by unfold rankOne; ring
  simp only [form, covariance, eq, mul_sub, sub_mul, Finset.sum_sub_distrib, Complex.sub_re, diag]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [show (∑ i, ∑ j, ∑ h, conj (x i) * rankOne (T h) α i j * x j) =
      ∑ h, ∑ i, ∑ j, conj (x i) * rankOne (T h) α i j * x j by
        rw [Finset.sum_comm (f := fun h i => ∑ j, conj (x i) * rankOne (T h) α i j * x j)]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm, Complex.re_sum]
  exact Finset.sum_congr rfl fun h _ => rankForm (T h) α x

theorem covariance_window {T : Fin k → Vec n} {b α s₁ γ : ℝ}
    (hα : 0 ≤ α) (hs : SpectralBound T s₁) (hm : γ ≤ b - α*s₁^2) :
    Window (covariance b α T) γ b := by
  intro x
  rw [covariance_form]
  have h := mul_le_mul_of_nonneg_left (hs x) hα
  have en : 0 ≤ energy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · linarith [mul_le_mul_of_nonneg_right hm en]
  · exact sub_le_self _ (mul_nonneg hα (Finset.sum_nonneg fun _ _ => sq_nonneg _))

def inputError (k f : ℕ) (α : ℝ) := 2 * ulp f + k * (4 * ulp f) * α

theorem assemble_near (f : ℕ) (b : ℝ) {α : ℝ} (hα : 0 ≤ α) (T : Fin k → Vec n) :
    Near (assemble f b α T) (covariance b α T) (inputError k f α) := by
  apply mirrorNear (covariance_herm _ _ _)
  intro i j
  unfold covariance inputError
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((∑ h, times f (T h i) (conj (T h j))) * α) _).trans ?_
  apply add_le_add (roundErr _ _)
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα,
    ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_right _ hα
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _h : Fin k, 4 * ulp f := Finset.sum_le_sum fun h _ => timesErr f _ _
    _ = _ := by simp

def Ready (n k f : ℕ) (γ b α : ℝ) :=
  n * inputError k f α + n^2 * error f (γ/2) (b+γ/2) ≤ γ/2

def totalError (n k f : ℕ) (γ b α : ℝ) :=
  residual n f γ b + n * inputError k f α

open Filter Topology in
theorem eventually_ready (n k : ℕ) {γ : ℝ} (b α : ℝ) (hg : 0 < γ) :
    ∀ᶠ f in atTop, Ready n k f γ b α := by
  have ht : Tendsto ulp atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h : Tendsto (fun f => n * inputError k f α +
      (n:ℝ)^2 * error f (γ/2) (b+γ/2)) atTop (𝓝 0) := by
    unfold error localError inputError
    simpa using (((ht.const_mul 2).add (((ht.const_mul 4).const_mul (k:ℝ)).mul_const α)).const_mul
      (n:ℝ)).add ((ht.const_mul (2*(b+γ/2) + (4+2*sizeLimit (γ/2) (b+γ/2)))).const_mul ((n:ℝ)^2))
  exact h.eventually (ge_mem_nhds (by positivity : (0:ℝ) < γ/2))

/-- End-to-end spectral block theorem from the singular value margin.
The estimate includes fixed-point Gram accumulation, elimination and the
rounded square-root pass. The inputs T, b and α are decoded values. -/
theorem trapdoor (f : ℕ) {T : Fin k → Vec n} {b α s₁ γ : ℝ}
    (hα : 0 ≤ α) (hg : 0 < γ) (hs : SpectralBound T s₁)
    (hm : γ ≤ b - α*s₁^2) (hf : Ready n k f γ b α) :
    let F := factor f (assemble f b α T)
    (∀ i, γ/2 ≤ F.D i) ∧
    frobenius (product F) (covariance b α T) ≤
      n * (n * error f (γ/2) (b+γ/2) + inputError k f α) ∧
    frobenius (gram f F) (covariance b α T) ≤ totalError n k f γ b α := by
  have hn := assemble_near f b hα T
  have he : 0 ≤ inputError k f α := by unfold inputError ulp; positivity
  have hw : Window (assemble f b α T) (γ - n * inputError k f α) (b + n * inputError k f α) := by
    intro x
    have h := abs_le.mp (hn.form_bound he x)
    have w := covariance_window hα hs hm x
    constructor <;> linarith
  have g : 0 < γ/2 := by positivity
  have b' : 0 ≤ b+γ/2 := by nlinarith [mul_nonneg hα (sq_nonneg s₁)]
  unfold Ready at hf
  obtain ⟨hd, hl, h⟩ := elimination f g b' (A := assemble f b α T)
    (mirrorHerm _) hw (by linarith) (by linarith)
  have err := error_pos f g b'
  refine ⟨fun i => (hd i).1, (h.compose hn).frob (by positivity), ?_⟩
  unfold totalError residual
  dsimp only
  rw [← mul_add]
  apply (((gramNear f g.le hd hl).compose h).compose hn).frob
  unfold rootError sizeLimit ulp
  positivity

theorem unit_lower (f : ℕ) (A : Mat n) :
    (∀ i, (factor f A).L i i = 1) ∧ (∀ j i, i < j → (factor f A).L j i = 0) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨hd, hz⟩ := ih (trailing f A)
    rw [factor]
    constructor
    · intro i
      cases i using Fin.cases <;> simp [prepend, column, hd]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [prepend]
      exact hz _ _

end
end AdvancedEncryption.ExpLUT.Practical.LDL

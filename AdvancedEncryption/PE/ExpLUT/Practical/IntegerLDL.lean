module

public import PE.ExpLUT.Practical.LDL

/-!
Executable integer implementation of the LDL recurrence. The decoded
matrix proof in LDL applies through a refinement equality for every
intermediate trailing matrix. Integers here have unbounded range.
-/
@[expose] public section
namespace AdvancedEncryption.ExpLUT.Practical.IntegerLDL
open scoped ComplexConjugate
open FixedPoint
variable {n : ℕ}

structure Pair where
  re : ℤ
  im : ℤ

abbrev Mat (n : ℕ) := Fin n → Fin n → Pair
abbrev Vec (n : ℕ) := Fin n → Pair

def sub (x y : Pair) : Pair := ⟨x.re - y.re, x.im - y.im⟩
def adj (x : Pair) : Pair := ⟨x.re, -x.im⟩
def scale (f : ℕ) (x : Pair) (d : ℤ) : Pair := ⟨mul f x.re d, mul f x.im d⟩
def divide (f : ℕ) (x : Pair) (d : ℤ) : Pair :=
  ⟨FixedPoint.div f x.re d, FixedPoint.div f x.im d⟩
def times (f : ℕ) (x y : Pair) : Pair :=
  ⟨mul f x.re y.re - mul f x.im y.im, mul f x.re y.im + mul f x.im y.re⟩

def column (f : ℕ) (A : Mat (n+1)) : Vec (n+1) :=
  Fin.cons ⟨2^f,0⟩ fun i => divide f (A i.succ 0) (A 0 0).re

def trailing (f : ℕ) (A : Mat (n+1)) : Mat n :=
  let l := column f A
  let m (i j : Fin n) := sub (A i.succ j.succ)
    (times f (scale f (l i.succ) (A 0 0).re) (adj (l j.succ)))
  fun i j => if i = j then ⟨(m i j).re,0⟩ else if j < i then m i j else adj (m j i)

structure Factors (n : ℕ) where
  D : Fin n → ℤ
  L : Fin n → Vec n

def factor (f : ℕ) : {m : ℕ} → Mat m → Factors m
  | 0, _ => ⟨Fin.elim0, Fin.elim0⟩
  | _+1, A =>
    let F := factor f (trailing f A)
    ⟨Fin.cons (A 0 0).re F.D, Fin.cons (column f A) (fun i => Fin.cons ⟨0,0⟩ (F.L i))⟩

def roots (f : ℕ) (F : Factors n) (i : Fin n) := sqrtRaw f (F.D i).toNat

def scaled (f : ℕ) (F : Factors n) (i j : Fin n) : Pair :=
  scale f (F.L i j) (roots f F i)

noncomputable section

def read (f : ℕ) (x : Pair) : ℂ := ⟨decode f x.re, decode f x.im⟩
def matrix (f : ℕ) (A : Mat n) : LDL.Mat n := fun i j => read f (A i j)
def factors (f : ℕ) (F : Factors n) : LDL.Factors n :=
  ⟨fun i => decode f (F.D i), fun i j => read f (F.L i j)⟩

private theorem read_scale (f : ℕ) (x : Pair) (d : ℤ) :
    read f (scale f x d) = LDL.roundC f (read f x * decode f d) := by
  apply Complex.ext <;> simp [read, scale, LDL.roundC, mul_eq]

private theorem read_div (f : ℕ) (x : Pair) (d : ℤ) :
    read f (divide f x d) = LDL.roundC f (read f x / (decode f d : ℂ)) := by
  by_cases h : d = 0
  · subst d
    simp [read, divide, FixedPoint.div, LDL.roundC, decode, quantize, trunc]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv]
  apply Complex.ext <;> simp only [read, divide, LDL.roundC, FixedPoint.div_eq _ _ _ h,
    div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add]

private theorem read_times (f : ℕ) (x y : Pair) :
    read f (times f x y) = LDL.times f (read f x) (read f y) := by
  apply Complex.ext <;> simp [read, times, LDL.times, sub_exact, add_exact, mul_eq]

private theorem read_sub (f : ℕ) (x y : Pair) :
    read f (sub x y) = read f x - read f y := by
  apply Complex.ext <;> simp [read, sub, sub_exact]

private theorem read_adj (f : ℕ) (x : Pair) : read f (adj x) = conj (read f x) := by
  apply Complex.ext <;> simp [read, adj, decode, neg_div]

private theorem read_column (f : ℕ) (A : Mat (n+1)) (i : Fin (n+1)) :
    read f (column f A i) = LDL.column f (matrix f A) i := by
  cases i using Fin.cases
  · apply Complex.ext <;> simp [read, column, LDL.column, decode]
  · simp only [column, LDL.column, Fin.cons_succ, read_div]
    rfl

theorem trailing_eq (f : ℕ) (A : Mat (n+1)) :
    matrix f (trailing f A) = LDL.trailing f (matrix f A) := by
  funext i j
  have diag (x : Pair) : read f ⟨x.re,0⟩ = ((read f x).re : ℂ) := by
    apply Complex.ext <;> simp only [read, Complex.ofReal_re, Complex.ofReal_im]
    simp [decode]
  unfold matrix trailing LDL.trailing LDL.mirror
  dsimp only
  split_ifs <;> simp only [diag, read_adj, read_sub, read_times, read_scale, read_column] <;> rfl

theorem factor_eq (f : ℕ) (A : Mat n) :
    factors f (factor f A) = LDL.factor f (matrix f A) := by
  induction n with
  | zero =>
    rw [factor, LDL.factor]
    exact congrArg₂ LDL.Factors.mk (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [factor, LDL.factor, ← trailing_eq, ← ih]
    apply congrArg₂ LDL.Factors.mk
    · funext i
      cases i using Fin.cases <;> simp [factors, LDL.pivot, matrix, read]
    · funext i j
      cases i using Fin.cases
      · simp only [factors, Fin.cons_zero, read_column]
      · cases j using Fin.cases
        · apply Complex.ext <;> simp [factors, read, decode]
        · simp [factors]

theorem scaled_eq (f : ℕ) (F : Factors n) (i j : Fin n) (h : 0 ≤ F.D i) :
    read f (scaled f F i j) =
      LDL.scaled f ((factors f F).D i) ((factors f F).L i j) := by
  simp only [scaled, roots, read_scale, LDL.scaled, factors, ← root_decode, Int.toNat_of_nonneg h]

def gram (f : ℕ) (F : Factors n) : LDL.Mat n := fun i j =>
  ∑ k, read f (scaled f F k i) * conj (read f (scaled f F k j))

/-- Every division uses a strictly positive raw pivot and the integer
square-root pass realizes the same residual bound as the decoded algorithm. -/
theorem certified (f : ℕ) (A : Mat n) {γ b : ℝ} (hg : 0 < γ) (hb : 0 ≤ b)
    (ha : LDL.Herm (matrix f A)) (hw : LDL.Window (matrix f A) γ b)
    (hf : LDL.Precise n f γ b) :
    let F := factor f A
    (∀ i, 0 < F.D i ∧ γ/2 ≤ decode f (F.D i)) ∧
    LDL.frobenius (LDL.product (factors f F)) (matrix f A) ≤
      n * (n * LDL.error f (γ/2) (b+γ/2)) ∧
    LDL.frobenius (gram f F) (matrix f A) ≤ LDL.residual n f γ b := by
  have hc := LDL.certified f hg hb ha hw hf
  rw [← factor_eq] at hc
  have pos (i : Fin n) : 0 < (factor f A).D i := by
    have h : 0 < decode f ((factor f A).D i) := lt_of_lt_of_le (by positivity) (hc.1 i)
    unfold decode at h
    have := (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < 2^f)).mp h
    exact_mod_cast this
  refine ⟨fun i => ⟨pos i, hc.1 i⟩, hc.2.1, ?_⟩
  have eq : gram f (factor f A) = LDL.gram f (factors f (factor f A)) := by
    funext i j
    apply Finset.sum_congr rfl
    intro k _
    rw [scaled_eq _ _ _ _ (pos k).le, scaled_eq _ _ _ _ (pos k).le]
  rw [eq]
  exact hc.2.2

end
end AdvancedEncryption.ExpLUT.Practical.IntegerLDL

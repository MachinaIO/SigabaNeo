import SigabaNeoStd.Lattices.Trapdoor.MP12.Precision

/-!
# The Neumann series behind the refinement of the CUDA perturbation test

`cuda/perturb.cuh` accepts a spherical proposal with probability `exp (-π δ)`, where
`δ = 2^-80 vᵀ (I - H)⁻¹ v` and `H = 2^-36 XᵀX`. The kernel never inverts `I - H`. It adds
the terms `v ⬝ᵥ H^j *ᵥ v` one at a time and encloses the remainder with the largest
absolute row sum of `H`.

A `Contraction H r` is a symmetric positive semidefinite matrix whose absolute row sums
are at most `r ≤ 1/2`. For the solution `y` of `y - H y = v` the remainder after the
terms `j ≤ k` is `(H^(k+1) v) ⬝ᵥ y`. `Contraction.series` shows that it lies in
`[0, 2 r^(k+1) ‖v‖²]`. No infinite sum or matrix inverse occurs in the statement.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Matrix
open SigabaNeo.Lattices.Trapdoor

variable {n : ℕ}

/-- A symmetric positive semidefinite matrix with absolute row sums at most `r ≤ 1/2`. -/
structure Contraction (H : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop where
  symm : Hᵀ = H
  psd : ∀ x : MP12.RV n, 0 ≤ x ⬝ᵥ H *ᵥ x
  rows : ∀ i, ∑ j, |H i j| ≤ r
  nonneg : 0 ≤ r
  half : r ≤ 1/2

private theorem symm_adjoint {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (x y : MP12.RV n) :
    x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hA]

private theorem young (a x y : ℝ) : x * (a * y) ≤ (|a| * x^2 + |a| * y^2) / 2 := by
  have h1 : x * (a * y) ≤ |a| * (|x| * |y|) := by
    calc x * (a * y) ≤ |x * (a * y)| := le_abs_self _
      _ = |a| * (|x| * |y|) := by rw [abs_mul, abs_mul]; ring
  have h2 : |x| * |y| ≤ (x^2 + y^2) / 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
  linarith

private theorem sq_smul (c : ℝ) (x : MP12.RV n) : MP12.sq (c • x) = c^2 * MP12.sq x := by
  simp [MP12.sq, mul_pow, Finset.mul_sum]

private theorem dot_sq_le (x y : MP12.RV n) : (x ⬝ᵥ y)^2 ≤ MP12.sq x * MP12.sq y :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

namespace Contraction

variable {H : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}

theorem adjoint (h : Contraction H r) (x y : MP12.RV n) :
    x ⬝ᵥ H *ᵥ y = (H *ᵥ x) ⬝ᵥ y := symm_adjoint h.symm x y

theorem pow_symm (h : Contraction H r) (j : ℕ) : (H^j)ᵀ = H^j := by
  rw [transpose_pow, h.symm]

/-- The row bound controls the supremum norm. -/
theorem sup_le (h : Contraction H r) {x : MP12.RV n} {M : ℝ} (hx : ∀ j, |x j| ≤ M)
    (i : Fin n) : |(H *ᵥ x) i| ≤ r * M := by
  have hM : 0 ≤ M := (abs_nonneg (x i)).trans (hx i)
  calc |(H *ᵥ x) i| = |∑ j, H i j * x j| := rfl
    _ ≤ ∑ j, |H i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |H i j| * M := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = (∑ j, |H i j|) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ r * M := mul_le_mul_of_nonneg_right (h.rows i) hM

/-- The row bound controls the bilinear form. Symmetry supplies the column sums. -/
theorem dot_le (h : Contraction H r) (x y : MP12.RV n) :
    x ⬝ᵥ H *ᵥ y ≤ r * (MP12.sq x + MP12.sq y) / 2 := by
  have cols : ∀ j, ∑ i, |H i j| ≤ r := fun j ↦ by
    have e : ∀ i, H i j = H j i := fun i ↦ congrFun (congrFun h.symm j) i
    simp only [e]
    exact h.rows j
  have e : x ⬝ᵥ H *ᵥ y = ∑ i, ∑ j, x i * (H i j * y j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  have A : ∑ i, ∑ j, |H i j| * x i^2 ≤ r * MP12.sq x := by
    rw [MP12.sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.rows i) (sq_nonneg _)
  have B : ∑ i, ∑ j, |H i j| * y j^2 ≤ r * MP12.sq y := by
    rw [Finset.sum_comm, MP12.sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (cols j) (sq_nonneg _)
  have C : ∑ i, ∑ j, x i * (H i j * y j) ≤
      ∑ i, ∑ j, (|H i j| * x i^2 + |H i j| * y j^2) / 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ young _ _ _
  have D : ∑ i, ∑ j, (|H i j| * x i^2 + |H i j| * y j^2) / 2 =
      (∑ i, ∑ j, |H i j| * x i^2 + ∑ i, ∑ j, |H i j| * y j^2) / 2 := by
    simp only [← Finset.sum_div, ← Finset.sum_add_distrib]
  linarith

/-- The Euclidean norm contracts by the same factor. -/
theorem sq_mulVec_le (h : Contraction H r) (x : MP12.RV n) :
    MP12.sq (H *ᵥ x) ≤ r^2 * MP12.sq x := by
  have e : x ⬝ᵥ H *ᵥ (H *ᵥ x) = MP12.sq (H *ᵥ x) := by rw [MP12.sq_dot, h.adjoint]
  rcases h.nonneg.eq_or_lt with h0 | hr
  · subst h0
    have t := h.dot_le x (H *ᵥ x)
    rw [e] at t
    linarith
  · have t := h.dot_le (r • x) (H *ᵥ x)
    rw [smul_dotProduct, smul_eq_mul, e, sq_smul] at t
    have t' : r * MP12.sq (H *ᵥ x) ≤ r * (r^2 * MP12.sq x) := by linarith
    exact le_of_mul_le_mul_left t' hr

theorem sq_pow_le (h : Contraction H r) (v : MP12.RV n) (j : ℕ) :
    MP12.sq ((H^j) *ᵥ v) ≤ r^(2*j) * MP12.sq v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec]
    calc MP12.sq (H *ᵥ ((H^j) *ᵥ v)) ≤ r^2 * MP12.sq ((H^j) *ᵥ v) := h.sq_mulVec_le _
      _ ≤ r^2 * (r^(2*j) * MP12.sq v) := mul_le_mul_of_nonneg_left ih (sq_nonneg r)
      _ = r^(2*(j+1)) * MP12.sq v := by ring

/-- Every term of the series is nonnegative. -/
theorem term_nonneg (h : Contraction H r) (v : MP12.RV n) (j : ℕ) :
    0 ≤ v ⬝ᵥ (H^j) *ᵥ v := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [two_mul, pow_add, ← mulVec_mulVec, symm_adjoint (h.pow_symm i), ← MP12.sq_dot]
    exact MP12.sq_nonneg' _
  · have e : H^(2*i+1) = H^i * (H * H^i) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [e, ← mulVec_mulVec, symm_adjoint (h.pow_symm i), ← mulVec_mulVec]
    exact h.psd _

variable {v y : MP12.RV n}

private theorem step (h : Contraction H r) (hy : y - H *ᵥ y = v) (x : MP12.RV n) :
    x ⬝ᵥ y = x ⬝ᵥ v + (H *ᵥ x) ⬝ᵥ y := by
  subst hy
  rw [dotProduct_sub, h.adjoint x y]
  ring

/-- The exact remainder after the first `m` terms. -/
theorem split (h : Contraction H r) (hy : y - H *ᵥ y = v) (m : ℕ) :
    v ⬝ᵥ y = ∑ j ∈ Finset.range m, v ⬝ᵥ (H^j) *ᵥ v + ((H^m) *ᵥ v) ⬝ᵥ y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have s := h.step hy ((H^m) *ᵥ v)
    rw [mulVec_mulVec, ← pow_succ', dotProduct_comm ((H^m) *ᵥ v) v] at s
    rw [Finset.sum_range_succ]
    linarith

theorem sq_solution_le (h : Contraction H r) (hy : y - H *ᵥ y = v) :
    MP12.sq y ≤ 4 * MP12.sq v := by
  have a : MP12.sq y / 2 ≤ v ⬝ᵥ y := by
    have t := h.dot_le y y
    have e : v ⬝ᵥ y = MP12.sq y - y ⬝ᵥ H *ᵥ y := by
      subst hy
      rw [sub_dotProduct, ← MP12.sq_dot, h.adjoint]
    have p := mul_nonneg (sub_nonneg.mpr h.half) (MP12.sq_nonneg' y)
    linarith
  have c := dot_sq_le v y
  by_contra hc
  rw [not_le] at hc
  have p : 0 < MP12.sq y := lt_of_le_of_lt (by linarith [MP12.sq_nonneg' v]) hc
  have b : (MP12.sq y / 2)^2 ≤ (v ⬝ᵥ y)^2 := pow_le_pow_left₀ (by positivity) a 2
  have q := mul_pos (sub_pos.mpr hc) p
  linarith

theorem remainder_abs (h : Contraction H r) (hy : y - H *ᵥ y = v) (m : ℕ) :
    |((H^m) *ᵥ v) ⬝ᵥ y| ≤ 2 * r^m * MP12.sq v := by
  refine abs_le_of_sq_le_sq ?_
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg h.nonneg m)) (MP12.sq_nonneg' v))
  calc (((H^m) *ᵥ v) ⬝ᵥ y)^2 ≤ MP12.sq ((H^m) *ᵥ v) * MP12.sq y := dot_sq_le _ _
    _ ≤ (r^(2*m) * MP12.sq v) * (4 * MP12.sq v) :=
        mul_le_mul (h.sq_pow_le v m) (h.sq_solution_le hy) (MP12.sq_nonneg' _)
          (mul_nonneg (pow_nonneg h.nonneg _) (MP12.sq_nonneg' v))
    _ = (2 * r^m * MP12.sq v)^2 := by ring

theorem remainder_nonneg (h : Contraction H r) (hy : y - H *ᵥ y = v) (m : ℕ) :
    0 ≤ ((H^m) *ᵥ v) ⬝ᵥ y := by
  have mono : ∀ N, ((H^(m+N)) *ᵥ v) ⬝ᵥ y ≤ ((H^m) *ᵥ v) ⬝ᵥ y := by
    intro N
    have a := h.split hy m
    have b := h.split hy (m+N)
    rw [Finset.sum_range_add] at b
    have c : 0 ≤ ∑ x ∈ Finset.range N, v ⬝ᵥ (H^(m+x)) *ᵥ v :=
      Finset.sum_nonneg fun _ _ ↦ h.term_nonneg _ _
    linarith
  by_contra hneg
  rw [not_le] at hneg
  have pos : 0 < 2 * MP12.sq v + 1 := by linarith [MP12.sq_nonneg' v]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (neg_pos.mpr hneg) pos) (by norm_num : (1/2 : ℝ) < 1)
  have hN' := (lt_div_iff₀ pos).mp hN
  have t := (abs_le.mp (h.remainder_abs hy (m+N))).1
  have q : r^(m+N) * MP12.sq v ≤ (1/2 : ℝ)^N * MP12.sq v :=
    mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ h.nonneg h.half _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left N m)))
      (MP12.sq_nonneg' v)
  have w : (0 : ℝ) < (1/2)^N := by positivity
  linarith [mono N]

/-- The partial sum through `H^k` misses `v ⬝ᵥ y` by a nonnegative amount of at most
`2 r^(k+1) ‖v‖²`. -/
theorem series (h : Contraction H r) (hy : y - H *ᵥ y = v) (k : ℕ) :
    0 ≤ v ⬝ᵥ y - ∑ j ∈ Finset.range (k+1), v ⬝ᵥ (H^j) *ᵥ v ∧
      v ⬝ᵥ y - ∑ j ∈ Finset.range (k+1), v ⬝ᵥ (H^j) *ᵥ v ≤ 2 * r^(k+1) * MP12.sq v := by
  have s := h.split hy (k+1)
  have a := h.remainder_nonneg hy (k+1)
  have b := (abs_le.mp (h.remainder_abs hy (k+1))).2
  constructor <;> linarith

/-- The first term is a lower bound for every partial sum. -/
theorem first_le (h : Contraction H r) (v : MP12.RV n) (k : ℕ) :
    MP12.sq v ≤ ∑ j ∈ Finset.range (k+1), v ⬝ᵥ (H^j) *ᵥ v := by
  have t := Finset.single_le_sum (f := fun j ↦ v ⬝ᵥ (H^j) *ᵥ v)
    (fun j _ ↦ h.term_nonneg v j) (Finset.mem_range.mpr (Nat.succ_pos k))
  simpa [MP12.sq_dot] using t

end Contraction
end SigabaNeo.Lattices.GPU.Trapdoor

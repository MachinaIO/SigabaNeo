import SigabaNeoStd.Lattices.GPU.Trapdoor.Iteration

/-!
# The eleven-word accumulator in `decision_kernel`

Each call to `add_term` adds a signed, shifted 128-bit reduction to the
little-endian 352-bit buffer. A negative argument complements all eleven
words, including zero words above its magnitude, and supplies the initial
carry. The truncation is performed after each addition.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Accumulator

set_option exponentiation.threshold 400

def part (y : ℤ) (s i : ℕ) :=
  if s + 128 ≤ 32*i then 0 else Planes.window |y| s (32*i) 32

def pair (x y : ℤ) (s i : ℕ) :=
  x / 2^(32*i) % 2^32 + if y < 0 then 2^32-1-part y s i else part y s i

def carry (x y : ℤ) (s : ℕ) : ℕ → ℤ
  | 0 => if y < 0 then 1 else 0
  | i+1 => (pair x y s i + carry x y s i) / 2^32

def written (x y : ℤ) (s n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (pair x y s i + carry x y s i) % 2^32 * 2^(32*i)

def addTerm (x y : ℤ) (s : ℕ) := written x y s 11

variable {y : ℤ}

theorem part_eq (hy : |y| < 2^127) (s i : ℕ) :
    part y s i = |y| * 2^s / 2^(32*i) % 2^32 := by
  unfold part
  split
  · rename_i h
    have ht : |y| * 2^s < 2^(32*i) := by
      refine (mul_lt_mul_of_pos_right hy (by positivity : (0:ℤ) < 2^s)).trans_le ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [Int.ediv_eq_zero_of_lt (by positivity) ht, Int.zero_emod]
  · exact Planes.window_eq _ _ _ le_rfl

/-- At most 33 bits are used by the 64-bit temporary. -/
theorem range (x : ℤ) (hy : |y| < 2^127) (s i : ℕ) :
    0 ≤ carry x y s i ∧ carry x y s i ≤ 1 ∧
    0 ≤ pair x y s i + carry x y s i ∧ pair x y s i + carry x y s i < 2^33 := by
  have h : 0 ≤ carry x y s i ∧ carry x y s i ≤ 1 := by
    induction i with
    | zero => rw [carry]; split <;> omega
    | succ i ih =>
      rw [carry, pair, part_eq hy]
      split <;> omega
  refine ⟨h.1, h.2, ?_⟩
  rw [pair, part_eq hy]
  split <;> omega

private theorem written_lt (x y : ℤ) (s n : ℕ) :
    0 ≤ written x y s n ∧ written x y s n < 2^(32*n) := by
  induction n with
  | zero => simp [written]
  | succ n ih =>
    rw [written, Finset.sum_range_succ, Nat.mul_succ, pow_add]
    rw [written] at ih
    have h := Int.emod_lt_of_pos (pair x y s n + carry x y s n) (by norm_num : (0:ℤ) < 2^32)
    have a := mul_le_mul_of_nonneg_right (show
      (pair x y s n + carry x y s n) % 2^32 ≤ 2^32-1 by omega)
      (by positivity : (0:ℤ) ≤ 2^(32*n))
    exact ⟨add_nonneg ih.1 (mul_nonneg (Int.emod_nonneg _ (by norm_num)) (by positivity)),
      by linarith [ih.2]⟩

/-- Extract a single completed limb, even after all higher limbs have been written. -/
theorem written_word (x y : ℤ) (s : ℕ) {i n : ℕ} (hi : i < n) :
    written x y s n / 2^(32*i) % 2^32 = (pair x y s i + carry x y s i) % 2^32 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : written x y s (n+1) = written x y s n +
        (pair x y s n + carry x y s n) % 2^32 * 2^(32*n) := by
      rw [written,written,Finset.sum_range_succ]
    rw [e]
    by_cases he : n = i
    · subst n
      have h := written_lt x y s i
      rw [Int.add_mul_ediv_right _ _ (by positivity),Int.ediv_eq_zero_of_lt h.1 h.2,
        zero_add,Int.emod_emod]
    · have lt : i < n := by omega
      rw [show (2:ℤ)^(32*n) = (2^(32*(n-i-1)) * 2^32) * 2^(32*i) by
        rw [← pow_add,← pow_add];congr 1;omega,← mul_assoc,← mul_assoc,
        Int.add_mul_ediv_right _ _ (by positivity),Int.add_mul_emod_self_right]
      exact ih lt

private theorem conservation (x y : ℤ) (s n : ℕ) :
    written x y s n + carry x y s n * 2^(32*n) =
      (∑ i ∈ Finset.range n, pair x y s i * 2^(32*i)) + carry x y s 0 := by
  induction n with
  | zero => simp [written]
  | succ n ih =>
    rw [written, Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_succ, pow_add, carry.eq_2]
    rw [written] at ih
    have e := Int.emod_add_mul_ediv (pair x y s n + carry x y s n) (2^32)
    linear_combination ih + (2:ℤ)^(32*n) * e

private theorem ones (n : ℕ) :
    ∑ i ∈ Finset.range n, ((2:ℤ)^32-1) * 2^(32*i) = 2^(32*n)-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, pow_add]
    ring

theorem addTerm_eq (x : ℤ) (hy : |y| < 2^127) (s : ℕ) :
    addTerm x y s = (x + y * 2^s) % 2^352 := by
  have a := congrArg (fun z : ℤ ↦ z % 2^(32*11)) (conservation x y s 11)
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (written_lt _ _ _ _).1
    (written_lt _ _ _ _).2] at a
  refine a.trans ?_
  simp only [pair, part_eq hy, add_mul, Finset.sum_add_distrib, Planes.lower_sum, carry]
  by_cases h : y < 0
  · simp only [h, ite_true, abs_of_neg h, sub_mul ((2:ℤ)^32-1),
      Finset.sum_sub_distrib, ones, Planes.lower_sum]
    rw [show x % 2^(32*11) + (2^(32*11)-1-(-y * 2^s) % 2^(32*11)) + 1 =
      x % 2^(32*11) - (-y * 2^s) % 2^(32*11) + 2^(32*11) by ring,
      Int.add_emod_right, Int.sub_emod_emod, Int.emod_sub_emod, neg_mul, sub_neg_eq_add]
  · simp only [h, ite_false, abs_of_nonneg (not_lt.mp h), add_zero, Planes.lower_sum,
      Int.add_emod_emod, Int.emod_add_emod]

def addTerms (x : ℤ) (y : ℕ → ℤ) (s : ℕ → ℕ) : ℕ → ℤ
  | 0 => x % 2^352
  | j+1 => addTerm (addTerms x y s j) (y j) (s j)

theorem addTerms_eq (x : ℤ) {f : ℕ → ℤ} (s : ℕ → ℕ) (n : ℕ)
    (hf : ∀ j < n, |f j| < 2^127) :
    addTerms x f s n = (x + ∑ j ∈ Finset.range n, f j * 2^(s j)) % 2^352 := by
  induction n with
  | zero => simp [addTerms]
  | succ n ih =>
    rw [addTerms, addTerm_eq _ (hf n (by omega)), ih (fun j hj ↦ hf j (by omega)),
      Int.emod_add_emod, Finset.sum_range_succ, add_assoc]

end SigabaNeo.Lattices.GPU.Trapdoor.Accumulator

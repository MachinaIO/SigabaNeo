import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One output coefficient of the CUDA matrix product

This file restates, over `ℕ` with explicit reductions modulo `2^64` and `2^128`, the
arithmetic that `raw_matrix_mul_kernel` of
`SigabaNeoStd/Lattices/GPU/Trapdoor/cuda/transforms.cuh` performs for one active output
coefficient with `transpose_rhs = false`. The inputs are the `m = left_columns` gathered
operands `x j` (from the left matrix) and `y j` (from the right matrix) and the addend `a`
loaded when `accumulate` is set.

The four thread rows `threadIdx.y = 0, 1, 2, 3` each sum the products of the indices
`threadIdx.y, threadIdx.y + 4, …` in a 128-bit accumulator, reduce it with `raw_wide_mod`
and store a 64-bit partial sum. Thread row `0` then folds the partial sums and the addend
with `add_mod_u64`. For `1 < p < 2^31` the kernel chooses `batch = 63`, and for `m ≤ 196`
a slice has at most `49` terms, so no intermediate flush happens and the accumulator
cannot wrap. The theorems state that the result is the canonical residue of the dot
product plus the addend. This model starts after the memory reads of each operand.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Transform.Dot

open Finset

/-! ## Word arithmetic -/

/-- `add_mod_u64`: the wrapped 64-bit sum, corrected when it wrapped or reached `p`. -/
def addMod64 (a b p : ℕ) : ℕ :=
  let s := (a + b) % 2 ^ 64
  if s < a ∨ p ≤ s then (s + 2 ^ 64 - p) % 2 ^ 64 else s

/-- `mul_mod_u64`: the 128-bit product reduced modulo `p` and truncated to 64 bits. -/
def mulMod64 (a b p : ℕ) : ℕ := a * b % p % 2 ^ 64

/-- `raw_wide_mod`: a 64-bit reduction when the high word is zero, else a 128-bit one. -/
def wideMod (v p : ℕ) : ℕ :=
  if v / 2 ^ 64 % 2 ^ 64 = 0 then (if v % 2 ^ 64 < p then v % 2 ^ 64 else v % 2 ^ 64 % p)
  else v % p

/-- The `batch` constant of the kernel, from `bits = 64 - __clzll(modulus)`. -/
def batch (p : ℕ) : ℕ :=
  let bits := Nat.size p
  let headroom := if bits ≤ 63 then 128 - 2 * bits else 0
  if 6 ≤ headroom then 63 else if headroom ≠ 0 then 2 ^ headroom - 1 else 0

/-- `add_mod_u64` is exact for canonical operands and every 64-bit modulus, including
the case where the 64-bit sum wraps. -/
theorem addMod64_eq {a b p : ℕ} (hp : p ≤ 2 ^ 64) (ha : a < p) (hb : b < p) :
    addMod64 a b p = (a + b) % p := by
  have e : (a + b) % p = if a + b < p then a + b else a + b - p := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (not_lt.mp h), Nat.mod_eq_of_lt (by omega)]
  rw [e, addMod64]
  norm_num only at hp ⊢
  split_ifs <;> omega

/-- `raw_wide_mod` is the residue of every 128-bit value, whichever branch it takes. -/
theorem wideMod_eq {v p : ℕ} (hv : v < 2 ^ 128) : wideMod v p = v % p := by
  unfold wideMod
  split_ifs with h1 h2
  · have : v % 2 ^ 64 = v := by norm_num only at hv h1 ⊢; omega
    rw [this] at h2 ⊢
    exact (Nat.mod_eq_of_lt h2).symm
  · have : v % 2 ^ 64 = v := by norm_num only at hv h1 ⊢; omega
    rw [this]
  · rfl

/-- The kernel accumulates `63` products between reductions for a modulus below `2^31`. -/
theorem batch_eq {p : ℕ} (hp : p < 2 ^ 31) : batch p = 63 := by
  have h : Nat.size p ≤ 31 := Nat.size_le.mpr hp
  simp only [batch]
  split_ifs <;> first | rfl | omega

/-! ## One slice -/

/-- The gathered operand, read only at the indices below `m` that the loop visits. -/
def gather {m : ℕ} (x : Fin m → ℕ) (j : ℕ) : ℕ := if h : j < m then x ⟨j, h⟩ else 0

/-- The product the loop adds at index `j`, and zero past the loop bound. -/
def term (u v : ℕ → ℕ) (m j : ℕ) : ℕ := if j < m then u j * v j else 0

/-- The loop `for (inner = i; inner < m; inner += 4)` with state `(sum, wide)` and the
counter `pending`. The first argument bounds the number of iterations. -/
def loop (p B : ℕ) (u v : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, s, w, _ => (s, w)
  | f + 1, i, s, w, pd =>
    if i < m then
      if B = 0 then loop p B u v m f (i + 4) (addMod64 s (mulMod64 (u i) (v i) p) p) w pd
      else if pd + 1 = B then
        loop p B u v m f (i + 4) s (wideMod ((w + u i * v i) % 2 ^ 128) p) 0
      else loop p B u v m f (i + 4) s ((w + u i * v i) % 2 ^ 128) (pd + 1)
    else (s, w)

/-- The 64-bit partial sum that thread row `t` stores. -/
def slice (p : ℕ) {m : ℕ} (x y : Fin m → ℕ) (t : ℕ) : ℕ :=
  let r := loop p (batch p) (gather x) (gather y) m m t 0 0 0
  if batch p ≠ 0 then wideMod r.2 p % 2 ^ 64 else r.1

/-- With `batch = 63`, fewer than `63` pending terms and no 128-bit overflow, the loop
never flushes and returns the exact sum of the products it visits. -/
theorem loop_eq {p : ℕ} {u v : ℕ → ℕ} {m : ℕ} :
    ∀ f i s w pd, m ≤ i + 4 * (62 - pd) → pd ≤ 62 →
      w + ∑ k ∈ range f, term u v m (i + 4 * k) < 2 ^ 128 →
      loop p 63 u v m f i s w pd = (s, w + ∑ k ∈ range f, term u v m (i + 4 * k)) := by
  intro f
  induction f with
  | zero => intros; simp [loop]
  | succ f ih =>
    intro i s w pd h1 h2 h3
    have e : ∑ k ∈ range (f + 1), term u v m (i + 4 * k)
        = ∑ k ∈ range f, term u v m (i + 4 + 4 * k) + term u v m i := by
      rw [sum_range_succ']
      simp only [Nat.mul_zero, Nat.add_zero]
      congr 1
      exact sum_congr rfl fun k _ => by rw [show i + 4 * (k + 1) = i + 4 + 4 * k by ring]
    rw [e] at h3 ⊢
    by_cases hi : i < m
    · have hpd : pd + 1 ≠ 63 := by omega
      have ht : term u v m i = u i * v i := by simp [term, hi]
      rw [ht] at h3 ⊢
      have hw : (w + u i * v i) % 2 ^ 128 = w + u i * v i := Nat.mod_eq_of_lt (by omega)
      rw [loop]
      simp only [hi, hpd, hw, OfNat.ofNat_ne_zero, ↓reduceIte]
      rw [ih (i + 4) s (w + u i * v i) (pd + 1) (by omega) (by omega) (by omega)]
      congr 1
      omega
    · have hz : ∑ k ∈ range f, term u v m (i + 4 + 4 * k) = 0 :=
        sum_eq_zero fun k _ => by
          have : ¬i + 4 + 4 * k < m := by omega
          simp [term, this]
      rw [loop, hz]
      simp [hi, term]

theorem gather_lt {p m : ℕ} {x : Fin m → ℕ} (hp : 0 < p) (hx : ∀ j, x j < p) (j : ℕ) :
    gather x j < p := by
  unfold gather
  split_ifs
  exacts [hx _, hp]

theorem term_lt {p m : ℕ} {x y : Fin m → ℕ} (hp : 0 < p) (hp' : p < 2 ^ 31)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (j : ℕ) :
    term (gather x) (gather y) m j ≤ 2 ^ 62 := by
  unfold term
  split_ifs
  · calc gather x j * gather y j ≤ 2 ^ 31 * 2 ^ 31 :=
          Nat.mul_le_mul (by have := gather_lt hp hx j; omega)
            (by have := gather_lt hp hy j; omega)
      _ = 2 ^ 62 := by norm_num
  · exact Nat.zero_le _

/-- A slice is the canonical residue of the sum of the products at `t, t + 4, …`. -/
theorem slice_eq {p m : ℕ} {x y : Fin m → ℕ} (hp : 1 < p) (hp' : p < 2 ^ 31)
    (hm : m ≤ 196) (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (t : ℕ) :
    slice p x y t = (∑ k ∈ range m, term (gather x) (gather y) m (t + 4 * k)) % p := by
  have hb : ∑ k ∈ range m, term (gather x) (gather y) m (t + 4 * k) ≤ 196 * 2 ^ 62 := by
    calc _ ≤ (range m).card • 2 ^ 62 :=
          sum_le_card_nsmul _ _ _ fun k _ => term_lt (by omega) hp' hx hy _
      _ ≤ 196 * 2 ^ 62 := by
          rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ hm
  have hlt : ∑ k ∈ range m, term (gather x) (gather y) m (t + 4 * k) < 2 ^ 128 :=
    lt_of_le_of_lt hb (by norm_num)
  unfold slice
  simp only [batch_eq hp']
  rw [loop_eq m t 0 0 0 (by omega) (by omega) (by simpa using hlt)]
  simp only [Nat.zero_add, ne_eq, Nat.reduceEqDiff, not_false_eq_true, ite_true]
  rw [wideMod_eq hlt]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by omega)) (by omega))

/-! ## The four slices and the addend -/

/-- The value stored without `accumulate`: thread row `0` folds the partial sums. -/
def product (p : ℕ) {m : ℕ} (x y : Fin m → ℕ) : ℕ :=
  addMod64 (addMod64 (addMod64 (slice p x y 0) (slice p x y 1) p) (slice p x y 2) p)
    (slice p x y 3) p

/-- The value stored with `accumulate`: the folded product plus the addend. -/
def run (p : ℕ) {m : ℕ} (x y : Fin m → ℕ) (a : ℕ) : ℕ := addMod64 (product p x y) a p

/-- The four strides of step `4` partition an initial segment. -/
theorem sum_strides (g : ℕ → ℕ) (n : ℕ) :
    ∑ t ∈ range 4, ∑ k ∈ range n, g (t + 4 * k) = ∑ j ∈ range (4 * n), g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
    simp only [sum_range_succ _ n, sum_add_distrib, ih, sum_range_succ _ (4 * n + 1 + 1 + 1),
      sum_range_succ _ (4 * n + 1 + 1), sum_range_succ _ (4 * n + 1), sum_range_succ _ (4 * n)]
    simp only [sum_range_succ, sum_range_zero, Nat.zero_add]
    ring_nf

/-- The products visited by the four slices are exactly the terms of the dot product. -/
theorem sum_slices {m : ℕ} (x y : Fin m → ℕ) :
    ∑ t ∈ range 4, ∑ k ∈ range m, term (gather x) (gather y) m (t + 4 * k)
      = ∑ j, x j * y j := by
  rw [sum_strides,
    ← sum_subset (range_subset_range.mpr (by omega : m ≤ 4 * m))
      (fun j _ hj => by simp only [term]; rw [ite_eq_right (by simpa using hj)]),
    ← Fin.sum_univ_eq_sum_range (fun j => term (gather x) (gather y) m j)]
  exact sum_congr rfl fun j _ => by simp [term, gather]

/-- The folded product is the canonical residue of the dot product. -/
theorem product_eq {p m : ℕ} {x y : Fin m → ℕ} (hp : 1 < p) (hp' : p < 2 ^ 31)
    (hm : m ≤ 196) (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) :
    product p x y = (∑ j, x j * y j) % p := by
  have hp0 : 0 < p := by omega
  have h64 : p ≤ 2 ^ 64 := by omega
  have lt : ∀ n : ℕ, n % p < p := fun n => Nat.mod_lt _ hp0
  rw [← sum_slices]
  simp only [product, slice_eq hp hp' hm hx hy, sum_range_succ, sum_range_zero, Nat.zero_add]
  rw [addMod64_eq h64 (lt _) (lt _), addMod64_eq h64 (lt _) (lt _),
    addMod64_eq h64 (lt _) (lt _)]
  simp only [Nat.add_mod, Nat.mod_mod]

theorem product_lt {p m : ℕ} {x y : Fin m → ℕ} (hp : 1 < p) (hp' : p < 2 ^ 31)
    (hm : m ≤ 196) (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) : product p x y < p := by
  rw [product_eq hp hp' hm hx hy]
  exact Nat.mod_lt _ (by omega)

/-- Over `ℕ` the stored word is the residue of the dot product plus the addend. -/
theorem run_eq_mod {p m : ℕ} {x y : Fin m → ℕ} {a : ℕ} (hp : 1 < p) (hp' : p < 2 ^ 31)
    (hm : m ≤ 196) (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (ha : a < p) :
    run p x y a = ((∑ j, x j * y j) + a) % p := by
  rw [run, addMod64_eq (by omega) (product_lt hp hp' hm hx hy) ha,
    product_eq hp hp' hm hx hy, Nat.mod_add_mod]

/-- The stored word is canonical. -/
theorem run_lt {p m : ℕ} {x y : Fin m → ℕ} {a : ℕ} (hp : 1 < p) (hp' : p < 2 ^ 31)
    (hm : m ≤ 196) (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (ha : a < p) :
    run p x y a < p := by
  rw [run_eq_mod hp hp' hm hx hy ha]
  exact Nat.mod_lt _ (by omega)

/-- The stored word is the dot product plus the addend in `ZMod p`. -/
theorem run_eq {p m : ℕ} {x y : Fin m → ℕ} {a : ℕ} (hp : 1 < p) (hp' : p < 2 ^ 31)
    (hm : m ≤ 196) (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (ha : a < p) :
    (run p x y a : ZMod p) = (∑ j, (x j : ZMod p) * y j) + a := by
  rw [run_eq_mod hp hp' hm hx hy ha, ZMod.natCast_mod]
  push_cast
  rfl

/-- Passing zero gives the same word as the path without `accumulate`. -/
theorem run_zero {p m : ℕ} {x y : Fin m → ℕ} (hp : 1 < p) (hp' : p < 2 ^ 31)
    (hm : m ≤ 196) (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) :
    run p x y 0 = product p x y := by
  rw [run_eq_mod hp hp' hm hx hy (by omega), product_eq hp hp' hm hx hy, Nat.add_zero]

end SigabaNeo.Lattices.GPU.Trapdoor.Transform.Dot

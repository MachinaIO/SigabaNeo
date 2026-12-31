import SigabaNeoStd.Lattices.GPU.Trapdoor.Refine
import SigabaNeoStd.Lattices.Trapdoor.MP12.SamplePre

/-!
# The carry chain of `advance_kernel`

`advance_kernel` in `cuda/perturb.cuh` receives eleven exactly recovered integer planes
`r 0, …, r 10` of one coordinate. Their weighted sum `∑ j, r j * 2^(24 j)` is the
coordinate of `K w` in units of `2^-208`. The kernel runs thirteen carry steps, the last
two without an input, keeps the low 24 bits of every step and stores the eleven radix
`2^24` digits of the carried number that start at bit 36. The highest stored digit is
signed.

`result_eq` proves that the stored digits recombine to `⌊(∑ j, r j * 2^(24 j)) / 2^36⌋`
whenever that floor fits 264 signed bits. `acc_bound` shows that planes of size at most
`2^59` keep the `int64_t` accumulator and carry far from overflow, so the model over `ℤ`
is the machine computation. `floorIterates_step` identifies the result with one step of
`floorIterates` for `D = 2^208` and `H = 2^-36 XᵀX`.

The recovery of the planes from their residues is proved separately. Here `r` is the
exact signed value returned by `recover`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Planes

open Matrix
open SigabaNeo.Lattices.Trapdoor
open SigabaNeo.Lattices.Trapdoor.MP12 (Integral realM)

/-- The addend of step `j`: a recovered plane for `j < 11`, nothing in the two extensions. -/
def input (r : ℕ → ℤ) (j : ℕ) : ℤ := if j < 11 then r j else 0

/-- The value `c` of step `j`: the incoming carry `c >> 24` plus the addend. -/
def acc (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => input r 0
  | j+1 => acc r j / 2^24 + input r (j+1)

/-- `digit = uint32_t(c) & mask24`. -/
def digit (r : ℕ → ℤ) (j : ℕ) : ℤ := acc r j % 2^24

/-- The masked word `((prev >> 12) | (digit << 12)) & mask24` of step `k+2`. -/
def word (r : ℕ → ℤ) (k : ℕ) : ℤ := digit r (k+1) / 2^12 + digit r (k+2) % 2^12 * 2^12

/-- The value written by `store_digit`: plane 10 is read as a signed 24-bit integer. -/
def stored (r : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k = 10 ∧ 2^23 ≤ word r k then word r k - 2^24 else word r k

/-- The integer represented by the eleven stored planes. -/
def result (r : ℕ → ℤ) : ℤ := ∑ k ∈ Finset.range 11, stored r k * 2^(24*k)

/-- The integer represented by the eleven recovered planes. -/
def planeSum (r : ℕ → ℤ) : ℤ := ∑ j ∈ Finset.range 11, r j * 2^(24*j)

/-- The `uint32_t` expression handed to `store_digit` masks to `word`. The left shift
drops the high bits of `digit`, and the two parts do not overlap. -/
theorem masked_word (prev digit : ℕ) (hp : prev < 2^24) :
    ((prev >>> 12) ||| (digit <<< 12 % 2^32)) % 2^24 = prev / 2^12 + digit % 2^12 * 2^12 := by
  have e : digit <<< 12 % 2^32 = (digit % 2^20) <<< 12 := by
    simp only [Nat.shiftLeft_eq]
    omega
  have l : prev >>> 12 < 2^12 := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  rw [e, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt l, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Bit 23 of a 24-bit word is set exactly when the word is at least `2^23`. -/
theorem sign_bit (d : ℕ) (h : d < 2^24) : d &&& 2^23 ≠ 0 ↔ 2^23 ≤ d := by
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases c : d / 2^23 % 2 = 1 <;> simp only [c, decide_true, decide_false,
    Bool.toNat_true, Bool.toNat_false] <;> omega

/-- The digits and the pending carry always represent the planes consumed so far. -/
theorem carried (r : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range m, digit r j * 2^(24*j) + (acc r m - input r m) * 2^(24*m) =
      ∑ j ∈ Finset.range m, input r j * 2^(24*j) := by
  induction m with
  | zero => simp [acc]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    have e := Int.emod_add_mul_ediv (acc r m) (2^24)
    simp only [acc, digit, add_sub_cancel_right]
    rw [show 24*(m+1) = 24*m + 24 by ring, pow_add]
    linear_combination (2:ℤ)^(24*m) * e

/-- The stored planes hold the floor of the recovered sum divided by `2^36`. -/
theorem result_eq (r : ℕ → ℤ) (lo : -2^263 ≤ planeSum r / 2^36)
    (hi : planeSum r / 2^36 < 2^263) : result r = planeSum r / 2^36 := by
  have h := carried r 13
  have hs : ∑ j ∈ Finset.range 13, input r j * 2^(24*j) = planeSum r := by
    rw [Finset.sum_range_succ (n := 12), Finset.sum_range_succ (n := 11), planeSum]
    simp only [input, lt_irrefl, show ¬ 12 < 11 by omega, ite_false,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range.mp hj, ite_true]
  rw [hs] at h
  have b : ∀ j, 0 ≤ digit r j ∧ digit r j < 2^24 := fun j ↦
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4
  have b5 := b 5; have b6 := b 6; have b7 := b 7; have b8 := b 8; have b9 := b 9
  have b10 := b 10; have b11 := b 11; have b12 := b 12; have b0 := b 0
  clear b hs
  rw [← h] at lo hi ⊢
  set_option exponentiation.threshold 400 in
  norm_num [result, stored, word, Finset.sum_range_succ] at lo hi ⊢
  split_ifs <;> omega

/-- Planes of size at most `2^59` keep the accumulator within `2^59 + 2^36`, so neither
the `int64_t` sum nor the carry wraps. -/
theorem acc_bound (r : ℕ → ℤ) (hr : ∀ j, |r j| ≤ 2^59) (j : ℕ) :
    |acc r j| ≤ 2^59 + 2^36 ∧ |acc r j / 2^24| ≤ 2^36 := by
  have hin : ∀ j, |input r j| ≤ 2^59 := fun j ↦ by
    unfold input
    split
    · exact hr j
    · norm_num
  have key : ∀ j, |acc r j| ≤ 2^59 + 2^36 := fun j ↦ by
    induction j with
    | zero => exact (hin 0).trans (by norm_num)
    | succ j ih =>
      have a := hin (j+1)
      rw [acc]
      rw [abs_le] at *
      omega
  have a := key j
  refine ⟨a, ?_⟩
  rw [abs_le] at *
  omega

/-! ## The step of the rounded recurrence -/

variable {m n : ℕ}

/-- Exact recoveries of the products with the digit planes of `W` sum to `K W`. -/
theorem planeSum_mulVec (K : Matrix (Fin n) (Fin n) ℤ) (a : ℕ → Fin n → ℤ) (W : Fin n → ℤ)
    (hW : ∀ l, W l = ∑ j ∈ Finset.range 11, a j l * 2^(24*j)) (i : Fin n) :
    planeSum (fun j ↦ (K *ᵥ a j) i) = (K *ᵥ W) i := by
  simp only [planeSum, mulVec, dotProduct, hW, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- One step of `floorIterates` on a vector of multiples of `2^-208` is the integer floor
of `K W / 2^36` for the integer Gram matrix `K = XᵀX`. -/
theorem floorIterates_step (X : Integral m n) (v : MP12.RV n) (j : ℕ) (W : Fin n → ℤ)
    (hW : ∀ l, floorIterates (scaledGram (realM X)) v (2^208) j l = W l / 2^208)
    (i : Fin n) :
    floorIterates (scaledGram (realM X)) v (2^208) (j+1) i =
      ((((Xᵀ * X) *ᵥ W) i / 2^36 : ℤ) : ℝ) / 2^208 := by
  have e : (realM X)ᵀ * realM X = (Xᵀ * X).map (Int.castRingHom ℝ) := by
    rw [realM, Matrix.map_mul, Matrix.transpose_map]
  have x : (2:ℝ)^208 * (scaledGram (realM X) *ᵥ floorIterates (scaledGram (realM X)) v
      (2^208) j) i = (((Xᵀ * X) *ᵥ W) i : ℤ) / ((2^36 : ℕ) : ℝ) := by
    rw [funext hW, scaledGram, e]
    simp only [mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom,
      smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by field_simp; ring
  change (⌊(2:ℝ)^208 * _⌋ : ℝ) / 2^208 = _
  rw [x, Int.floor_div_natCast, Int.floor_intCast]
  norm_num

end SigabaNeo.Lattices.GPU.Trapdoor.Planes

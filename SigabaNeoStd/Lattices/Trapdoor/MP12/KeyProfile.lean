import SigabaNeoStd.Lattices.Trapdoor.MP12.FiniteGen
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
# The fixed key generation profile of the CUDA sampler

The constants are those of `SigabaNeoStd/Lattices/GPU/Trapdoor/cuda/mp12.cuh`. The
root of `X^N + 1` is the base of `roots_kernel` in `operations.cuh`. The generic
lemmas take any power-of-two degree and any parameters. Only the last section fixes
the numbers. The gadget and the number of gadget columns stay free.

The regularity term `w / 2^137` dominates the bound. It is the value of the
leftover hash bound at these parameters, so no smaller bound follows from it.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Profile

open Cslib Cslib.Probability Algo.Rejection
open scoped ENNReal Cslib.Probability.PMF

section Generic

variable {N k q : ℕ} [Fact q.Prime]

/-- The odd powers of a primitive `2N`-th root, in increasing order of the exponent. -/
def splitOfRoot (hN : N = 2 ^ k) (hq : q ≠ 2) (ψ : ZMod q) (h : ψ ^ N = -1) : Split N q where
  root i := ψ ^ (2 * i.val + 1)
  inj := by
    subst hN
    have hne : ¬ψ ^ 2 ^ k = 1 := by
      have : Fact (2 < q) := ⟨by
        have := (Fact.out : q.Prime).two_le
        omega⟩
      rw [h]
      exact ZMod.neg_one_ne_one
    have ho : orderOf ψ = 2 ^ (k + 1) :=
      orderOf_eq_prime_pow hne (by rw [pow_succ, pow_mul, h]; norm_num)
    intro i j e
    have := pow_injOn_Iio_orderOf (x := ψ) (x₁ := 2 * i.val + 1) (x₂ := 2 * j.val + 1)
      (by simp only [Set.mem_Iio, ho, pow_succ]; omega)
      (by simp only [Set.mem_Iio, ho, pow_succ]; omega) e
    exact Fin.ext (by omega)
  eq i := by rw [← pow_mul, mul_comm, pow_mul, h, Odd.neg_one_pow ⟨i.val, rfl⟩]

omit [Fact q.Prime] in
/-- An explicit form of the regularity error when `N (q-1) / d^m` is small. -/
theorem genError_le {m w d : ℕ} (hq : 1 ≤ q) (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (h : 2 * N * ((q : ℝ) - 1) ≤ c ^ 2 * (d : ℝ) ^ m) :
    genError N m w q d ≤ w * (c / 2) := by
  unfold genError
  have hD : (0 : ℝ) < (d : ℝ) ^ m := by positivity
  have hq' : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hq)
  set x := ((q : ℝ) - 1) / (d : ℝ) ^ m with hx
  have hx0 : 0 ≤ x := div_nonneg hq' hD.le
  have hy : 2 * (N * x) ≤ c ^ 2 := by
    rw [hx, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hD]
    linarith
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc hc1
  have hP : (1 + x) ^ N - 1 ≤ c ^ 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using sq_nonneg c
    have hx1 : x ≤ 1 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have hb : 1 + (N : ℝ) * (-x) ≤ (1 + -x) ^ N := one_add_mul_le_pow (by linarith) N
    have hP0 : (0 : ℝ) ≤ (1 + x) ^ N := by positivity
    have hm : (1 + x) ^ N * (1 + -x) ^ N ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have h1 : (1 + x) ^ N * (1 - N * x) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) hP0).trans hm
    nlinarith
  gcongr
  exact Real.sqrt_le_iff.mpr ⟨hc, hP⟩

theorem failure_eq (M n : ℕ) [NeZero n] [NeZero M] :
    Algo.Rejection.failure M n = ENNReal.ofReal (((M % n : ℕ) : ℝ) / (M : ℝ)) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  rw [Algo.Rejection.failure, ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

omit [Fact q.Prime] in
theorem drawError_eq (N m w η ta tt : ℕ) [NeZero q] :
    drawError N m w q η ta tt = ENNReal.ofReal
      (((m * N : ℕ) : ℝ) * (((2 ^ 64 % q : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ)) ^ ta +
        ((w * (m * N) : ℕ) : ℝ) *
          (((2 ^ 64 % (2 * η + 1) : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ)) ^ tt) := by
  rw [drawError, failure_eq, failure_eq, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end Generic

/-! ## The CUDA constants -/

/-- Lucas certificate with the generator 31. Here `q - 1 = 2^27 * 3 * 5`. -/
theorem prime_q : Nat.Prime 2013265921 := by
  refine lucas_primality _ 31 (by reduce_mod_char) ?_
  intro p hp hd
  have hd' : p ∣ 2 ^ 27 * 3 * 5 := by simpa using hd
  have hp' : p = 2 ∨ p = 3 ∨ p = 5 := by
    rcases (Nat.Prime.dvd_mul hp).mp hd' with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h))
  rcases hp' with rfl | rfl | rfl
  · rw [show (2013265921 - 1) / 2 = 1006632960 by norm_num]
    reduce_mod_char
    decide
  · rw [show (2013265921 - 1) / 3 = 671088640 by norm_num]
    reduce_mod_char
    decide
  · rw [show (2013265921 - 1) / 5 = 402653184 by norm_num]
    reduce_mod_char
    decide

scoped instance : Fact (Nat.Prime 2013265921) := ⟨prime_q⟩

/-- The base of `roots_kernel` is a root of `X^1024 + 1`. -/
theorem root_pow : (1340477990 : ZMod 2013265921) ^ 1024 = -1 := by
  reduce_mod_char

/-- The splitting of `X^1024 + 1` modulo `q` by the odd powers of the CUDA root. -/
def split : Split 1024 2013265921 :=
  splitOfRoot (k := 10) (by norm_num) (by norm_num) 1340477990 root_pow

/-- The total distinguishing bound for `w` gadget columns. -/
noncomputable def keyError (w : ℕ) : ℝ≥0∞ := (w + 1) / 2 ^ 137

theorem keyError_eq (w : ℕ) : keyError w = ENNReal.ofReal (((w : ℝ) + 1) / 2 ^ 137) := by
  rw [keyError, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]

theorem genError_le_profile (w : ℕ) :
    genError 1024 136 w 2013265921 (2 * 2 + 1) ≤ (w : ℝ) / 2 ^ 137 := by
  have h := genError_le (N := 1024) (q := 2013265921) (m := 136) (w := w) (d := 2 * 2 + 1)
    (c := 1 / 2 ^ 136) (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  ring

theorem drawError_le_profile {w : ℕ} (hw : w ≤ 60) :
    drawError 1024 136 w 2013265921 2 5 3 ≤ ENNReal.ofReal (1 / 2 ^ 137) := by
  rw [drawError_eq]
  apply ENNReal.ofReal_le_ofReal
  have hw' : (w : ℝ) ≤ 60 := by exact_mod_cast hw
  norm_num
  linarith

variable {w : ℕ}

/-- The public row of the CUDA profile, with failure visible, is within
`(w + 1) / 2^137` of a uniform row. The gadget is arbitrary. -/
theorem public_closeTo_uniform_fine (hw : w ≤ 60)
    (g : Fin w → Negacyclic (ZMod 2013265921) 1024) :
    CloseTo (((PMF.uniformOfFintype (KeyTape 1024 136 w 5 3)).map (trapGenWords 2 g)).map
      (Option.map Prod.fst)) ((PMF.uniformOfFintype (Row 1024 136 w 2013265921)).map some)
      (keyError w) := by
  refine (MP12.public_closeTo_uniform split 136 5 3 (η := 2) (by norm_num) g).mono ?_
  rw [keyError_eq]
  refine (add_le_add (drawError_le_profile hw)
    (ENNReal.ofReal_le_ofReal (genError_le_profile w))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem keyError_le (hw : w ≤ 60) : keyError w ≤ (2 ^ 131 : ℝ≥0∞)⁻¹ := by
  have hw' : (w : ℝ) ≤ 60 := by exact_mod_cast hw
  have h : ((w : ℝ) + 1) / 2 ^ 137 ≤ (2 ^ 131)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith
  rw [keyError_eq]
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_ofNat]

/-- `MP12.public_closeTo_uniform` at `N = 1024`, `q = 2013265921`, `m = 136`, `η = 2`,
`ta = 5`, `tt = 3`, for at most 60 gadget columns and any gadget. No hypothesis on the
modulus or on the splitting remains. -/
theorem public_closeTo_uniform (hw : w ≤ 60)
    (g : Fin w → Negacyclic (ZMod 2013265921) 1024) :
    CloseTo (((PMF.uniformOfFintype (KeyTape 1024 136 w 5 3)).map (trapGenWords 2 g)).map
      (Option.map Prod.fst)) ((PMF.uniformOfFintype (Row 1024 136 w 2013265921)).map some)
      (2 ^ 131 : ℝ≥0∞)⁻¹ :=
  (public_closeTo_uniform_fine hw g).mono (keyError_le hw)

end SigabaNeo.Lattices.Trapdoor.MP12.Profile

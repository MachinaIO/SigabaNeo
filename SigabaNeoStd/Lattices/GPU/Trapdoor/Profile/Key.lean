import SigabaNeoStd.Lattices.Trapdoor.MP12.FiniteGen
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
# The fixed key generation profile of the CUDA sampler

The constants are those of `SigabaNeoStd/Lattices/GPU/Trapdoor/cuda/mp12.cuh`. The
root of `X^N + 1` is the base of `roots_kernel` in `operations.cuh`. Only the gadget and the number
of gadget columns stay free.

The regularity term `w / 2^137` dominates the bound. It is the value of the
leftover hash bound at these parameters, so no smaller bound follows from it.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Profile

open SigabaNeo.Lattices.NTT (Split splitOfRoot)

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor MP12
open scoped ENNReal Cslib.Probability.PMF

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

end SigabaNeo.Lattices.GPU.Trapdoor.Profile

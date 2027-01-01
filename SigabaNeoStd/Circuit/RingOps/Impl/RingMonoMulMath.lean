import SigabaNeoStd.Circuit.RingOps.Component
import SigabaNeoStd.Machines.Prog.WordModBlocks

/-!
# The words of a monomial

The coefficients of `X^p` in `ℤ_{2^K − 1}[X]/(X^N + 1)` as `K`-bit words: with `t = p mod 2N`,
coefficient `i < N` is `1` if `t = i`, `−1` if `t = i + N`, and `0` otherwise. For `K ≥ 2` the
words of `1` and `−1 = 2^K − 2` are `0^{K−1} 1` and `1^{K−1} 0`; for `K = 1` the ring is zero and
for `K = 0` the words are empty. All cases are the word `cw K [t = i] [t = i + N]`: `K − 1` copies
of the bit of `−1`, then the bit of `1` when `K ≥ 2` (`coef_word`).
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Lattices Cslib

namespace MonoMulTM

/-- The word of a coefficient: `K − 1` copies of `mi`, then `pl` when `K ≥ 2` (no bit when
`K = 0`). -/
def cw (K : ℕ) (pl mi : Bool) : List Bool :=
  List.replicate (K - 1) mi ++ (if K = 0 then [] else [pl && decide (2 ≤ K)])

@[simp] theorem length_cw (K : ℕ) (pl mi : Bool) : (cw K pl mi).length = K := by
  unfold cw; split_ifs <;> simp <;> omega

theorem bitsVal_replicate_true : ∀ a : ℕ, bitsVal (List.replicate a true) = 2 ^ a - 1
  | 0 => rfl
  | a + 1 => by
    rw [List.replicate_succ, bitsVal, List.length_replicate, bitsVal_replicate_true a]
    have := Nat.one_le_two_pow (n := a)
    simp only [Bool.toNat_true, one_mul, pow_succ]
    omega

theorem bitsVal_replicate_false' : ∀ a : ℕ, bitsVal (List.replicate a false) = 0
  | 0 => rfl
  | a + 1 => by
    rw [List.replicate_succ, bitsVal, bitsVal_replicate_false' a]; simp

theorem val_neg_one (K : ℕ) (hK : 2 ≤ K) : (-1 : ZMod (modQ K)).val = 2 ^ K - 2 := by
  have h4 : 4 ≤ 2 ^ K := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have : Fact (1 < modQ K) := ⟨by simp only [modQ]; omega⟩
  rw [ZMod.neg_val, if_neg one_ne_zero, ZMod.val_one]
  simp only [modQ]; omega

theorem val_one' (K : ℕ) (hK : 2 ≤ K) : (1 : ZMod (modQ K)).val = 1 := by
  have h4 : 4 ≤ 2 ^ K := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have : Fact (1 < modQ K) := ⟨by simp only [modQ]; omega⟩
  exact ZMod.val_one _

/-- **The word of coefficient `i` of `X^p`.** -/
theorem coef_word (N K p i : ℕ) (hi : i < N) :
    Component.bitsBE K ((((monoX N : RR N K) ^ p).coeffs ⟨i, hi⟩).val % 2 ^ K) =
      cw K (decide (p % (2 * N) = i)) (decide (p % (2 * N) = i + N)) := by
  rw [coeffs_monoX_pow]
  have key : p % (2 * N) = p % N + N * (p / N % 2) := by rw [mul_comm 2 N, Nat.mod_mul]
  have hr : p % N < N := Nat.mod_lt _ (by omega)
  have hs : p / N % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [key]
  simp only
  generalize p % N = r at hr ⊢
  generalize p / N % 2 = s at hs ⊢
  rcases (by omega : K = 0 ∨ K = 1 ∨ 2 ≤ K) with rfl | rfl | hK
  · simp [cw, Component.bitsBE]
  · have hv : ∀ z : ZMod (modQ 1), z.val = 0 := fun z => by
      have : NeZero (modQ 1) := ⟨by simp [modQ]⟩
      have := ZMod.val_lt z
      simp only [modQ] at this
      omega
    rw [hv]
    simp [cw, Component.bitsBE]
  · have hK1 : K - 1 + 1 = K := by omega
    have h4 : 4 ≤ 2 ^ K := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    have hcw : ∀ pl mi : Bool, cw K pl mi = List.replicate (K - 1) mi ++ [pl] := by
      intro pl mi
      simp [cw, show K ≠ 0 by omega, show 2 ≤ K from hK]
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · by_cases h : i = r
      · subst h
        rw [if_pos rfl, if_pos rfl, val_one' K hK, Nat.mod_eq_of_lt (by omega), hcw]
        refine (eq_bitsBE (by simp [hK1]) ?_).symm
        rw [show decide (i + N * 0 = i + N) = false by simp; omega, bitsVal_append_one,
          bitsVal_replicate_false']
        simp
      · rw [if_neg h, ZMod.val_zero, Nat.zero_mod, hcw]
        refine (eq_bitsBE (by simp [hK1]) ?_).symm
        rw [show decide (r + N * 0 = i + N) = false by simp; omega,
          show decide (r + N * 0 = i) = false by simp; omega, bitsVal_append_one,
          bitsVal_replicate_false']
        simp
    · by_cases h : i = r
      · subst h
        rw [if_pos rfl, if_neg (by omega), val_neg_one K hK, Nat.mod_eq_of_lt (by omega), hcw]
        refine (eq_bitsBE (by simp [hK1]) ?_).symm
        rw [show decide (i + N * 1 = i + N) = true by simp,
          show decide (i + N * 1 = i) = false by simp; omega, bitsVal_append_one,
          bitsVal_replicate_true]
        have : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ', hK1]
        simp only [Bool.toNat_false]
        omega
      · rw [if_neg h, ZMod.val_zero, Nat.zero_mod, hcw]
        refine (eq_bitsBE (by simp [hK1]) ?_).symm
        rw [show decide (r + N * 1 = i + N) = false by simp; omega,
          show decide (r + N * 1 = i) = false by simp; omega, bitsVal_append_one,
          bitsVal_replicate_false']
        simp

/-- **The word of a monomial**: the coefficient words of `X^p`, in order. -/
theorem rcoefs_monoX (N K p : ℕ) :
    (rcoefs N K ((monoX N : RR N K) ^ p)).flatMap (Component.bitsBE K) =
      (List.range N).flatMap fun i => cw K (decide (p % (2 * N) = i)) (decide (p % (2 * N) = i + N)) := by
  rw [rcoefs, List.ofFn_eq_map, List.flatMap_map]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext i
  exact coef_word N K p i i.isLt

end MonoMulTM

end SigabaNeo.Circuit.RingOps

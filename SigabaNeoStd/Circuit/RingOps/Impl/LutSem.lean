import SigabaNeoStd.Circuit.RingOps.Impl.LutRunJ
import SigabaNeoStd.Circuit.RingOps.Impl.LutMath
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Pointwise

/-!
# The values of the `LutCoefs` loops are the closed form

`cT_eq`: the canonical value computed by the loop over the entries for coefficient `t` of element
`j` is the coefficient of the closed form of `LutMath.coeffs_lutCoefs`; `allOuts_eq`: the output
queue is the word of the meaning.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.Lattices Finset LutMath

theorem kS_eq {N W : ℕ} (hN : 0 < N) : ∀ j, kS N (2 * N / W) j = gGen N W ^ j % (2 * N)
  | 0 => by simp [kS]; rw [Nat.mod_eq_of_lt (by omega)]
  | j + 1 => by
    rw [kS, kS_eq hN j, pow_succ, gGen]
    have : gGen N W ^ j % (2 * N) + 2 * N / W * (gGen N W ^ j % (2 * N)) =
        (1 + 2 * N / W) * (gGen N W ^ j % (2 * N)) := by ring
    rw [gGen] at this; rw [this, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_comm]

theorem oS_eq {N k : ℕ} (hN : 0 < N) (hk : k < 2 * N) :
    ∀ i, oS N ((2 * N - k) % (2 * N)) 0 (List.replicate (2 * N) true) i = k * (2 * N - i) % (2 * N)
  | 0 => by simp [oS]
  | i + 1 => by
    rw [oS, oS_eq hN hk i]
    by_cases hi : i < 2 * N
    · have hne : (List.replicate (2 * N) true).drop i ≠ [] := by
        simp; omega
      rw [if_neg hne, Nat.mod_add_mod, Nat.add_mod_mod]
      have e : k * (2 * N - i) + (2 * N - k) = k * (2 * N - (i + 1)) + 2 * N := by
        have h1 : 2 * N - i = (2 * N - (i + 1)) + 1 := by omega
        rw [h1, Nat.mul_add, Nat.mul_one]; omega
      rw [e, Nat.add_mod_right]
    · have he : (List.replicate (2 * N) true).drop i = [] := by simp; omega
      rw [if_pos he, Nat.add_zero, Nat.mod_mod, show 2 * N - i = 0 by omega,
        show 2 * N - (i + 1) = 0 by omega]

theorem hd_zt_drop {N W j : ℕ} (hN : 0 < N) (i : ℕ) :
    hd ((zt N (gGen N W ^ j % (2 * N))).drop i) = flagM N W j i := by
  have hpar : gGen N W ^ j % (2 * N) % 2 = gGen N W ^ j % 2 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 N)]
  unfold zt flagM
  rw [hpar]
  by_cases h : gGen N W ^ j % 2 = 1
  · rw [if_pos h]
    have : ¬ (gGen N W ^ j % 2 = 0 ∧ 0 < i ∧ i ≤ N) := by omega
    rw [decide_eq_false this, List.drop_replicate]
    cases h' : N + 1 - i with
    | zero => rfl
    | succ m => rfl
  · rw [if_neg h]
    have h0 : gGen N W ^ j % 2 = 0 := by omega
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [List.drop_succ_cons, List.drop_replicate]
      by_cases hiN : i' < N
      · rw [decide_eq_true ⟨h0, by omega, by omega⟩]
        obtain ⟨m, hm⟩ : ∃ m, N - i' = m + 1 := ⟨N - i' - 1, by omega⟩
        rw [hm]; rfl
      · rw [decide_eq_false (by omega), show N - i' = 0 by omega]; rfl

/-- The value of the accumulator in `ZMod (2^K − 1)`. -/
theorem cast_pI {K a p v t N : ℕ} (ha : a < 2 ^ K) (hv : v < 2 * N) :
    ((pI K a p v t N : ℕ) : ZMod (2 ^ K - 1)) = p + a * LutMath.ind N v t := by
  have h1 : (((2 ^ K - 1 - a : ℕ)) : ZMod (2 ^ K - 1)) = -a := by
    rcases Nat.lt_or_ge a (2 ^ K - 1) with h | h
    · rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    · have : a = 2 ^ K - 1 := by omega
      subst this; simp
  unfold pI LutMath.ind
  rw [cast_mfold, caddPre, Nat.cast_add, cast_mfold, caddPre, Nat.cast_add, Nat.mod_eq_of_lt hv]
  split_ifs <;> simp_all [h1] <;> ring

theorem cast_pS {N K t nk o0 p0 : ℕ} {c2 z : List Bool} {es as : ℕ → ℕ} (hN : 0 < N)
    (ho : o0 < 2 * N) (has : ∀ i, as i < 2 ^ K) :
    ∀ m, ((pS N K t nk o0 p0 c2 z es as m : ℕ) : ZMod (2 ^ K - 1)) = p0 +
      ∑ i ∈ range m, (as i : ZMod (2 ^ K - 1)) *
        LutMath.ind N (vI N (es i) (oS N nk o0 c2 i) (hd (z.drop i))) t
  | 0 => by simp [pS]
  | m + 1 => by
    rw [pS, cast_pI (has m) (vI_lt hN _), cast_pS hN ho has m, sum_range_succ, add_assoc]

/-- **The coefficient**: the value computed for coefficient `t` of element `j`. -/
theorem cT_eq {N K b md t j : ℕ} {L : List ℕ} {as : ℕ → ℕ} (hN : 0 < N) (hK : 0 < K)
    (ht : t < N)
    (has : ∀ i, as i < 2 ^ K)
    (hasv : ∀ i, (as i : ZMod (2 ^ K - 1)) = (2 : ZMod (modQ K)) ^ (K - b) * lutA K md (L.getD i 0)) :
    cT N K (2 ^ b) t ((2 * N - kS N (2 * N / 2 ^ b) j) % (2 * N)) (List.replicate (2 * N) true)
      (zt N (kS N (2 * N / 2 ^ b) j)) (fun i => lutE md (L.getD i 0) % (2 * N)) as =
      ((if md = 0 then lutc N K b (fun i => (monoX N : RR N K) ^ L.getD i 0) j
        else lutc N K b (fun i => ((L.getD i 0 : ℕ) : RR N K)) j).coeffs ⟨t, ht⟩).val % 2 ^ K := by
  have hk := kS_lt (d := 2 * N / 2 ^ b) hN j
  rw [coeffs_lutCoefs, cT, canonV_eq_val hK (pS_lt (by positivity) has _), cast_pS hN (by omega) has]
  have hq : (2 ^ K - 1 : ℕ) < 2 ^ K := by have := Nat.one_le_two_pow (n := K); omega
  have : NeZero (2 ^ K - 1) := ⟨by
    have : 2 ≤ 2 ^ K := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
    omega⟩
  rw [Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt _) hq)]
  congr 1
  rw [Nat.cast_zero, zero_add, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hasv, mul_assoc]
  congr 2
  unfold LutMath.ind
  rw [lutV_mod _ _ _ _ _ hN, kS_eq hN j, oS_eq hN (by rw [← kS_eq hN j]; exact hk),
    hd_zt_drop hN i, Nat.mod_eq_of_lt (vI_lt hN _)]
  unfold vI vM oM
  rw [Nat.mul_mod (gGen N (2 ^ b) ^ j % (2 * N)), Nat.mod_mod, ← Nat.mul_mod]

/-- **The output queue** is the word of the meaning. -/
theorem allOuts_eq {N K b md : ℕ} {L : List ℕ} {as : ℕ → ℕ} (hN : 0 < N) (hK : 0 < K)
    (has : ∀ i, as i < 2 ^ K)
    (hasv : ∀ i, (as i : ZMod (2 ^ K - 1)) = (2 : ZMod (modQ K)) ^ (K - b) * lutA K md (L.getD i 0)) :
    allOuts N K (2 ^ b) (2 * N / 2 ^ b) (List.replicate (2 * N) true)
      (fun i => lutE md (L.getD i 0) % (2 * N)) as (2 ^ b) =
      (rlist N K (2 ^ b) fun j => if md = 0 then lutc N K b (fun i => (monoX N : RR N K) ^ L.getD i 0) j
        else lutc N K b (fun i => ((L.getD i 0 : ℕ) : RR N K)) j).flatMap (Component.bitsBE K) := by
  unfold allOuts rlist
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun j _ => ?_
  unfold outs rcoefs
  rw [List.ofFn_eq_map, List.flatMap_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun t _ => ?_
  rw [cT_eq hN hK t.isLt has hasv]

end SigabaNeo.Circuit.RingOps.LutTM

import SigabaNeoStd.Machines.ComponentMachine.Words.Cond
import SigabaNeoStd.Machines.Prog.WordModBlocks

/-!
# Fixed-width counters of word machines

Binary registers of width `W` used as countdowns and counters: the zero word
`List.replicate W false`, the one word `(List.replicate W false ++ [true]).tail`, a countdown `a`
with `(bitsVal a + i) % 2^W = l` after `i` decrements from `l < 2^W` (`countdown_dec`,
`countdown_zero`), and a counter `Component.bitsBE W x` (`carryOp_add_succ`).
-/

namespace SigabaNeo.ComponentMachines.Words

open SigabaNeo.Tape SigabaNeo.Tape.Prog

theorem bitsVal_replicate_false (W : ℕ) : bitsVal (List.replicate W false) = 0 := by
  induction W with
  | zero => rfl
  | succ W ih => rw [List.replicate_succ, bitsVal_cons_false, ih]

theorem length_oneW (W : ℕ) : (List.replicate W false ++ [true]).tail.length = W := by simp

theorem bitsVal_oneW (W : ℕ) : bitsVal (List.replicate W false ++ [true]).tail = 1 % 2 ^ W := by
  cases W with
  | zero => rfl
  | succ W =>
    rw [List.replicate_succ, List.cons_append, List.tail_cons, bitsVal_append_one,
      bitsVal_replicate_false, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
    rfl

/-- A word equals the zero word of its width exactly when its value is `0`. -/
theorem eq_zeroW_iff {a : List Bool} {W : ℕ} (h : a.length = W) :
    a = List.replicate W false ↔ bitsVal a = 0 := by
  constructor
  · rintro rfl; exact bitsVal_replicate_false W
  · intro hv
    exact eq_of_bitsVal_eq (by simp [h]) (by rw [hv, bitsVal_replicate_false])

theorem bitsBE_mod' (W x : ℕ) : Circuit.Component.bitsBE W (x % 2 ^ W) = Circuit.Component.bitsBE W x := by
  simp only [Circuit.Component.bitsBE]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, hi]

/-- Incrementing a counter. -/
theorem carryOp_add_succ {W : ℕ} (x : ℕ) :
    (carryOp addBit (Circuit.Component.bitsBE W x) (List.replicate W false ++ [true]).tail).2 =
      Circuit.Component.bitsBE W (x + 1) := by
  rw [← bitsBE_mod' W (x + 1)]
  refine eq_bitsBE (by simp) ?_
  rw [bitsVal_add _ _ (by simp), bitsVal_bitsBE, bitsVal_oneW, Circuit.Component.length_bitsBE]
  exact (Nat.add_mod _ _ _).symm

/-- A countdown decremented once more. -/
theorem countdown_dec {W l i : ℕ} {a : List Bool} (ha : a.length = W)
    (h : (bitsVal a + i) % 2 ^ W = l) :
    (bitsVal (carryOp subBit a (List.replicate W false ++ [true]).tail).2 + (i + 1)) % 2 ^ W = l := by
  have hs := bitsVal_sub a (List.replicate W false ++ [true]).tail (by simp [ha])
  rw [bitsVal_oneW, ha] at hs
  have hpos : (0 : ℤ) < 2 ^ W := by positivity
  have key : ((bitsVal (carryOp subBit a (List.replicate W false ++ [true]).tail).2 + (i + 1) : ℕ)
      : ℤ) % 2 ^ W = ((bitsVal a + i : ℕ) : ℤ) % 2 ^ W := by
    push_cast
    rw [hs]
    have h1 : ((1 % 2 ^ W : ℕ) : ℤ) % 2 ^ W = 1 % 2 ^ W := by
      push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)
    rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
    rw [show ((bitsVal a : ℤ) - ((1 % 2 ^ W : ℕ) : ℤ)) + (i + 1) =
        ((bitsVal a : ℤ) + i) + (1 - ((1 % 2 ^ W : ℕ) : ℤ)) by ring]
    rw [Int.add_emod, Int.emod_eq_zero_of_dvd (a := 2 ^ W) (b := 1 - ((1 % 2 ^ W : ℕ) : ℤ)) ?_,
      add_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
    refine (Int.ModEq.dvd ?_)
    show ((1 % 2 ^ W : ℕ) : ℤ) % 2 ^ W = 1 % 2 ^ W
    exact h1
  rw [← h]
  exact_mod_cast (Int.natCast_mod _ _).symm.trans (key.trans (Int.natCast_mod _ _))

/-- The zero test of a countdown: the cut is passed, or reached now. -/
theorem countdown_zero {W l i : ℕ} {a : List Bool} (ha : a.length = W) (hl : l < 2 ^ W)
    (h : (bitsVal a + i) % 2 ^ W = l) :
    (decide (l < i) || decide (a = List.replicate W false)) = decide (l < i + 1) ∧
      (decide (a = List.replicate W false) && !decide (l < i)) = decide (i = l) := by
  have e := eq_zeroW_iff ha
  by_cases hli : l < i
  · simp [hli, show l < i + 1 by omega, show i ≠ l by omega]
  · have hi : i < 2 ^ W := by omega
    have : bitsVal a = 0 ↔ i = l := by
      constructor
      · intro h0; rw [h0, zero_add, Nat.mod_eq_of_lt hi] at h; exact h
      · intro hil
        subst hil
        have hb := bitsVal_lt a
        rw [ha] at hb
        rcases Nat.eq_zero_or_pos (bitsVal a) with h0 | h0
        · exact h0
        · exfalso
          rcases Nat.lt_or_ge (bitsVal a + i) (2 ^ W) with h2 | h2
          · rw [Nat.mod_eq_of_lt h2] at h; omega
          · have : (bitsVal a + i) % 2 ^ W = bitsVal a + i - 2 ^ W := by
              rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
            omega
    simp only [hli, decide_false, Bool.false_or, Bool.not_false, Bool.and_true]
    constructor
    · simp only [decide_eq_decide, e, this]; omega
    · simp only [e, this]

end SigabaNeo.ComponentMachines.Words

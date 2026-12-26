import SigabaNeoStd.Machines.Prog.ExactOblivious
import SigabaNeoStd.Machines.Prog.Words
import SigabaNeoStd.Machines.Prog.Arith

/-!
# Two-sided bounds on exact running times

`exactTime p s` (`SigabaNeoStd.Machines.Prog.Exact`) is the exact step count of the compiled
machine. Here it is related to simple expressions:

* `exactTime_le_timeBound`: it never exceeds the syntactic upper bound `timeBound p L` of
  `SigabaNeoStd.Machines.Prog.Basic` when every word is at most `L` long, so every existing upper
  bound (e.g. `bounds_addP`) bounds the exact time;
* `exactTime_prim`: a primitive takes exactly `2 (maxLen s + pad) + 3` steps;
* `le_exactTime_seq_left`, `le_exactTime_seq_right`: a sequence takes at least each part;
* `le_exactTime_loop`: a loop whose body leaves a tape `c` alone takes at least
  `|s i| (2 |s c| + 4)` steps, since every round sweeps a column machine over a word of length
  `|s c|`.

## Worked examples

* `exactTime_add`: the primitive addition `Prog.add i j` on a store of words at most `w` long, one
  of length `w`, takes exactly `2 w + 3` steps: `Θ(w)`.
* `exactTime_addP_bounds`: the bit-serial adder `addP` (one column sweep per bit, so quadratic) on
  words at most `w` long, with input `s 2` of length `w`, takes between `w (2 w + 4)` and
  `113 (w + 1)²` steps: `Θ(w²)`; and its exact time depends only on the word lengths
  (`exactTime_addP_eq`).
* `exactTime_mulP_le`: shift-and-add multiplication takes at most `276 (w + 1)³` steps. It branches
  on the bits of the multiplier with branches of different cost, so it is not oblivious.
-/

namespace SigabaNeo.Tape

open Cslib

variable {k : ℕ}

namespace Prog

/-! ### Upper bounds -/

/-- The words after a coin-free program are at most `lenBound p L` long. -/
theorem maxLen_run_le (p : Prog k) (hc : p.CoinFree) {L : ℕ} {s : Store k} (hs : maxLen s ≤ L) :
    maxLen (run p s) ≤ lenBound p L :=
  lenBound_spec p L s hs _ (by rw [law_eq_run_of_coinFree p hc s]; simp)

/-- The stores of a loop's rounds stay within the iterated length bound. -/
theorem maxLen_roundStep_iter (i : Fin k) (body : Prog k) (hc : body.CoinFree) {L : ℕ}
    {s : Store k} (hs : maxLen s ≤ L) :
    ∀ j, maxLen ((roundStep i body)^[j] s) ≤ (lenBound body)^[j] L
  | 0 => hs
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', roundStep]
    exact maxLen_run_le body hc ((maxLen_tailAt i _).trans (maxLen_roundStep_iter i body hc hs j))

/-- **The exact time never exceeds the syntactic time bound.** -/
theorem exactTime_le_timeBound (p : Prog k) (hc : p.CoinFree) :
    ∀ (L : ℕ) (s : Store k), maxLen s ≤ L → exactTime p s ≤ timeBound p L := by
  induction p with
  | prim p => intro L s hs; simp only [exactTime, timeBound]; omega
  | coin i => intro L s hs; simp only [exactTime, timeBound]; omega
  | seq p q ihp ihq =>
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    intro L s hs
    simp only [exactTime, timeBound]
    exact Nat.add_le_add (ihp hc.1 L s hs) (ihq hc.2 _ _ (maxLen_run_le p hc.1 hs))
  | ifBlank i p q ihp ihq =>
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    intro L s hs
    simp only [exactTime, timeBound]
    split_ifs
    · have := ihp hc.1 L s hs; omega
    · have := ihq hc.2 L s hs; omega
  | ifBit i p q ihp ihq =>
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    intro L s hs
    simp only [exactTime, timeBound]
    split_ifs
    · have := ihp hc.1 L s hs; omega
    · have := ihq hc.2 L s hs; omega
  | loop i body ih =>
    have hcb : body.CoinFree := hc
    intro L s hs
    rw [exactTime_loop]
    simp only [timeBound]
    set T := (Finset.range L).sup
      (fun j => roundTime (timeBound body) ((lenBound body)^[j] L)) with hT
    split_ifs with h0
    · omega
    · have hn : (s i).length ≤ L := (length_le_maxLen s i).trans hs
      have hterm : ∀ j ∈ Finset.range (s i).length,
          2 * maxLen ((roundStep i body)^[j] s) + 3 +
            exactTime body (tailAt i ((roundStep i body)^[j] s)) + 1 ≤ T + 1 := by
        intro j hj
        have hj' : j < L := lt_of_lt_of_le (Finset.mem_range.mp hj) hn
        have hm := maxLen_roundStep_iter i body hcb hs j
        have hb := ih hcb _ _ ((maxLen_tailAt i _).trans hm)
        have hsup := roundTime_le_sup body L hj'
        rw [← hT] at hsup
        have hr : roundTime (timeBound body) ((lenBound body)^[j] L) =
            (2 * (lenBound body)^[j] L + 3) + timeBound body ((lenBound body)^[j] L) := rfl
        omega
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
      have : (s i).length * (T + 1) ≤ L * (T + 1) := Nat.mul_le_mul_right _ hn
      omega

/-! ### Lower bounds -/

theorem le_exactTime_seq_left (p q : Prog k) (s : Store k) : exactTime p s ≤ exactTime (seq p q) s :=
  Nat.le_add_right _ _

theorem le_exactTime_seq_right (p q : Prog k) (s : Store k) :
    exactTime q (run p s) ≤ exactTime (seq p q) s :=
  Nat.le_add_left _ _

/-- **Loops sweep every round.** If the body of a well-formed coin-free loop leaves a tape `c ≠ i`
alone, every round sweeps a word of length `|s c|` and the loop takes at least
`|s i| (2 |s c| + 4)` steps. -/
theorem le_exactTime_loop (i c : Fin k) (body : Prog k) (hc : body.CoinFree)
    (hci : c ≠ i) (hpc : body.Preserves c) (s : Store k) :
    (s i).length * (2 * (s c).length + 4) ≤ exactTime (loop i body) s := by
  rw [exactTime_loop]
  split_ifs with h0
  · simp [h0]
  · have hpres : ∀ j, ((roundStep i body)^[j] s) c = s c := by
      intro j
      induction j with
      | zero => rfl
      | succ j ihj =>
        rw [Function.iterate_succ_apply', roundStep, run_eq_of_preserves body hc hpc, tailAt,
          Function.update_of_ne hci, ihj]
    have hterm : ∀ j ∈ Finset.range (s i).length, 2 * (s c).length + 4 ≤
        2 * maxLen ((roundStep i body)^[j] s) + 3 +
          exactTime body (tailAt i ((roundStep i body)^[j] s)) + 1 := by
      intro j _
      have := length_le_maxLen ((roundStep i body)^[j] s) c
      rw [hpres] at this
      omega
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    omega

/-! ### Worked examples -/

/-- **Primitive addition is `Θ(w)`**: exactly `2 maxLen s + 3` steps; on words at most `w` long,
one of them of length `w`, exactly `2 w + 3`. -/
theorem exactTime_add (i j : Fin k) (s : Store k) : exactTime (add i j) s = 2 * maxLen s + 3 := rfl

theorem exactTime_add_of_width (i j t : Fin k) {w : ℕ} (s : Store k) (hs : maxLen s ≤ w)
    (ht : (s t).length = w) : exactTime (add i j) s = 2 * w + 3 := by
  have := length_le_maxLen s t
  rw [exactTime_add]; omega

theorem coinFree_addP : addP.CoinFree := rfl
theorem coinFree_mulP : mulP.CoinFree := rfl

/-- The exact time of `addP` depends only on the word lengths. -/
theorem exactTime_addP_eq {s s' : Store 11} (hs : SameLens s s') :
    exactTime addP s = exactTime addP s' :=
  (obl_zipW faOp false).exactTime_eq hs

/-- **The bit-serial adder is `Θ(w²)`**: on words at most `w` long with input `s 2` of length
`w`, between `w (2 w + 4)` and `113 (w + 1)²` steps. -/
theorem exactTime_addP_bounds {w : ℕ} (s : Store 11) (hs : maxLen s ≤ w) (h2 : (s 2).length = w) :
    w * (2 * w + 4) ≤ exactTime addP s ∧ exactTime addP s ≤ 113 * (w + 1) ^ 2 := by
  refine ⟨?_, (exactTime_le_timeBound addP coinFree_addP w s hs).trans (bounds_addP w).2.1⟩
  -- the loop of the transducer runs `|s 2|` rounds, each sweeping the input `s 2`
  set s' := run (zipInit false) s with hs'
  have h10 : s' 10 = s 2 := by
    simp [hs', zipInit, run_takeHead]
  have h22 : s' 2 = s 2 := by
    simp [hs', zipInit, run_takeHead]
  have hloop := le_exactTime_loop 10 2 (zipBody faOp) rfl (by decide)
    (preserves_of_preservesB (by decide)) s'
  rw [h10, h22, h2] at hloop
  calc w * (2 * w + 4) ≤ exactTime (loop 10 (zipBody faOp)) s' := hloop
    _ ≤ exactTime (seq (loop 10 (zipBody faOp)) zipFin) s' := le_exactTime_seq_left _ _ _
    _ ≤ exactTime (zipP faOp false) s := le_exactTime_seq_right (zipInit false) _ s
    _ ≤ exactTime addP s := le_exactTime_seq_left _ _ _

/-- **Shift-and-add multiplication** on words at most `w` long takes at most `276 (w + 1)³`
steps. -/
theorem exactTime_mulP_le {w : ℕ} (s : Store 18) (hs : maxLen s ≤ w) :
    exactTime mulP s ≤ 276 * (w + 1) ^ 3 :=
  (exactTime_le_timeBound mulP coinFree_mulP w s hs).trans (bounds_mulP w).2.1

end Prog

end SigabaNeo.Tape

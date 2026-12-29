import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Oracle.Base

/-!
# The replaced oracle nodes: blocks of the table buffers

The table buffers hold one block of `B` elements per slot (`(List.range Q).flatMap f`). Reading
block `k` gives `f k` (`block_read`); writing block `k` replaces `f k` (`block_write`).
-/

namespace SigabaNeo.Lattices.PKE.Regev.Red.OracleProof

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

theorem length_flatMap_range (f : ℕ → List ℕ) (B : ℕ) (hf : ∀ i, (f i).length = B) (Q : ℕ) :
    ((List.range Q).flatMap f).length = Q * B := by
  induction Q with
  | zero => simp
  | succ Q ih => simp [List.range_succ, List.flatMap_append, ih, hf]; ring

theorem block_read (f : ℕ → List ℕ) (B : ℕ) (hf : ∀ i, (f i).length = B) :
    ∀ (Q k : ℕ), k < Q → (((List.range Q).flatMap f).drop (B * k)).take B = f k
  | 0, k, h => by omega
  | Q + 1, k, h => by
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hl := length_flatMap_range f B hf Q
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · have hk : B * k + B ≤ ((List.range Q).flatMap f).length := by
        rw [hl]; nlinarith
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length
        (by rw [List.length_drop]; omega)]
      exact block_read f B hf Q k h
    · subst h
      rw [List.drop_append_of_le_length (by rw [hl, mul_comm]),
        show B * k = ((List.range k).flatMap f).length by rw [hl, mul_comm], List.drop_length,
        List.nil_append, ← hf k, List.take_length]

theorem block_write (f : ℕ → List ℕ) (B : ℕ) (hf : ∀ i, (f i).length = B) (y : List ℕ)
    (hy : y.length = B) :
    ∀ (Q k : ℕ), k < Q →
      ((List.range Q).flatMap f).take (B * k) ++ y ++ ((List.range Q).flatMap f).drop (B * k + B) =
        (List.range Q).flatMap fun i => if i = k then y else f i
  | 0, k, h => by omega
  | Q + 1, k, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hl := length_flatMap_range f B hf Q
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · have hk : B * k + B ≤ ((List.range Q).flatMap f).length := by
        rw [hl]; nlinarith
      rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length hk,
        ← List.append_assoc, block_write f B hf y hy Q k h, if_neg (show ¬ Q = k by omega)]
    · subst h
      have e1 : ((List.range k).flatMap fun i => if i = k then y else f i) =
          (List.range k).flatMap f := by
        apply List.flatMap_congr
        intro i hi
        rw [if_neg (show ¬ i = k by simp at hi; omega)]
      rw [e1, if_pos rfl, show B * k = ((List.range k).flatMap f).length by rw [hl, mul_comm],
        List.take_append_of_le_length le_rfl, List.take_length]
      simp [List.drop_append, hf]

/-- One element per slot. -/
theorem map_eq_flatMap (g : ℕ → ℕ) (Q : ℕ) :
    (List.range Q).map g = (List.range Q).flatMap fun i => [g i] := by
  induction Q with
  | zero => rfl
  | succ Q ih => simp [List.range_succ, ih]

end SigabaNeo.Lattices.PKE.Regev.Red.OracleProof

import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Pointwise

/-!
# Negacyclic rotation of a ring word

A ring element of `ℤ_{2^K − 1}[X]/(X^N + 1)` is stored as `N` blocks of `K` bits, coefficient `0`
first. Multiplying by `X⁻¹` (`rhoG` of `SigabaNeoStd.Lattices.Algo.NegaG`) moves every coefficient
down by one and the negated coefficient `0` to the top; negation modulo `2^K − 1` is the bitwise
complement (`2^K − 1 − v`). On the word it is `K` rounds of a push of the complemented first bit:
`negRot C W e` with `|W| = K` (`run_negRot`). It is the shift of Horner's rule in `X⁻¹`
(`neg_rhoG_eG`), the building block of the ring products.
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {k : ℕ}

/-- `e := e.tail ++ [!hd e]`: rotate by one bit, complementing it. -/
def npush (e : Fin k) : Prog k := .ifBit e (sin false e) (sin true e)

@[simp] theorem run_npush (e : Fin k) (s : Store k) :
    run (npush e) s = Function.update s e ((s e ++ [!hd (s e)]).tail) := by
  simp only [npush, run_ifBit, run_sin]
  cases hd (s e) <;> simp

/-- `e := e.drop K ++ complement (e.take K)` for `K = |W|`: multiplication by `X⁻¹`. -/
def negRot (C W e : Fin k) : Prog k := cloop C W (npush e)

theorem run_negRot {C W e : Fin k} (hCe : C ≠ e) (s : Store k) (hC : s C = [])
    (hw : (s W).length ≤ (s e).length) :
    run (negRot C W e) s = Function.update s e
      ((s e).drop (s W).length ++ ((s e).take (s W).length).map (!·)) := by
  let G : ℕ → Store k := fun j =>
    Function.update s e ((s e).drop j ++ ((s e).take j).map (!·))
  refine run_cloop C W _ G s (by simp [G]) (by simp [G, hCe, hC]) fun j hj w => ?_
  have e1 : (Function.update (G j) C w) e = (s e).drop j ++ ((s e).take j).map (!·) := by
    simp [G, hCe.symm]
  rw [run_npush, e1, hd_drop_append (by omega), tail_drop_append (by omega)]
  have e2 : ((s e).take (j + 1)).map (!·) = ((s e).take j).map (!·) ++ [!hd ((s e).drop j)] := by
    rw [take_succ_hd (by omega), List.map_append]; rfl
  funext t
  simp only [G, Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp [e2])

theorem noGrow_negRot {C W e : Fin k} : (negRot C W e).NoGrow := rfl

theorem cnt_negRot (M : ℕ) (C W e : Fin k) (s : Store k) (hw : 0 < (s W).length) :
    cnt M (negRot C W e) s = 2 * M + 4 + (s W).length * (2 * M + 4 + (2 * M + 4)) := by
  rw [negRot, cnt_cloop_const M C W _ (2 * M + 4) (fun t => by
    simp only [npush, sin, cnt, Prim.pad, ite_self]; ring) s hw]

/-- The value of block `i` of the negacyclic rotation: block `i + 1`, or the complement of
block `0` at the top. -/
theorem blk_negRot {K N : ℕ} {l : List Bool} (hl : l.length = N * K) {i : ℕ} (hi : i < N) :
    blk K i (l.drop K ++ (l.take K).map (!·)) =
      if i + 1 < N then blk K (i + 1) l else 2 ^ K - 1 - blk K 0 l := by
  have hK : K ≤ l.length := by rw [hl]; exact Nat.le_mul_of_pos_left K (by omega)
  unfold blk
  split_ifs with h
  · have hlen : (i + 1) * K ≤ (l.drop K).length := by
      simp only [List.length_drop, hl]
      have := Nat.mul_le_mul_right K (show i + 2 ≤ N by omega)
      simp only [Nat.add_mul] at this ⊢; omega
    have h1 : i * K ≤ (l.drop K).length := le_trans (Nat.mul_le_mul_right K (Nat.le_succ i)) hlen
    have h2 : K ≤ ((l.drop K).drop (i * K)).length := by
      simp only [List.length_drop] at hlen ⊢; rw [Nat.succ_mul] at hlen; omega
    rw [List.drop_append_of_le_length h1, List.take_append_of_le_length h2, List.drop_drop,
      Nat.succ_mul, Nat.add_comm K]
  · have hi' : i + 1 = N := by omega
    have hd : (l.drop K).length = i * K := by
      simp only [List.length_drop, hl]; rw [← hi', Nat.succ_mul]; omega
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hd]), hd, Nat.sub_self, List.drop_zero,
      List.nil_append, List.take_of_length_le (by simp), Nat.zero_mul, List.drop_zero,
      Pointwise.bitsVal_map_not, List.length_take, Nat.min_eq_left hK]

end SigabaNeo.ComponentMachines.RingArithmetic

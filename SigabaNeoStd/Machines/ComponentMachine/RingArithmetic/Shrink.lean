import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Pointwise

/-!
# Shrinking a word by a factor

`shrink Cu Wc T X Wp` writes on `T` a word of `E` cells from a word `X` of `E K` cells and a
template `Wp` of `K` cells: a loop over `X` that copies `X` to `T` and shortens it in every round
but every `K`-th one (`run_shrink`). It never lengthens a word, so a counter of `E` rounds costs
`Θ(E K M)` steps instead of a multiplication of unary numbers.
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {k : ℕ}

/-- One round: shorten `T` except in every `K`-th round. -/
def shrinkBody (Wc T Wp : Fin k) : Prog k :=
  .seq (.prim (.tail Wc)) (.ifBlank Wc (.prim (.copy Wc Wp)) (.prim (.tail T)))

/-- `T := X.drop (E K − E)` for `|X| = E K`, `|Wp| = K`. -/
def shrink (Cu Wc T X Wp : Fin k) : Prog k :=
  seqs (.prim (.copy T X)) [.prim (.copy Wc Wp), cloop Cu X (shrinkBody Wc T Wp)]

section Shrink

variable {Cu Wc T X Wp : Fin k}

theorem run_shrink (h1 : Cu ≠ Wc) (h2 : Cu ≠ T) (h3 : Cu ≠ X) (h4 : Cu ≠ Wp) (h5 : Wc ≠ T)
    (h6 : Wc ≠ X) (h7 : Wc ≠ Wp) (h8 : T ≠ X) (h9 : T ≠ Wp) {K E : ℕ} (hK : 0 < K)
    (s : Store k) (hC : s Cu = []) (hX : (s X).length = E * K) (hW : (s Wp).length = K) :
    run (shrink Cu Wc T X Wp) s =
      Function.update (Function.update s Wc (s Wp)) T ((s X).drop (E * K - E)) := by
  let G : ℕ → Store k := fun j => Function.update (Function.update s Wc ((s Wp).drop (j % K))) T
    ((s X).drop (j - j / K))
  have hs0 : run (seqs (.prim (.copy T X)) [.prim (.copy Wc Wp)]) s = G 0 := by
    funext i
    simp only [run_seqs_cons, run_seqs_nil, run_copy, G, Nat.zero_mod, List.drop_zero,
      Nat.zero_div, Nat.sub_zero, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all)
  have hX' : (G 0 X).length = E * K := by simp [G, h6.symm, h8.symm, hX]
  have hloop := run_cloop Cu X (shrinkBody Wc T Wp) G (G 0) rfl
    (by rw [hX']; simp [G, h1, h2, hC]) (by
      rw [hX']
      intro j hj w
      have gv : ∀ t : Fin k, t ≠ Cu → t ≠ Wc → t ≠ T → (Function.update (G j) Cu w) t = s t := by
        intro t a1 a2 a3; simp [G, a1, a2, a3]
      have gWc : (Function.update (G j) Cu w) Wc = (s Wp).drop (j % K) := by simp [G, h1.symm, h5]
      have gT : (Function.update (G j) Cu w) T = (s X).drop (j - j / K) := by simp [G, h2.symm]
      rcases Pointwise.mod_div_succ hK j with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · have hb : ((s Wp).drop (j % K)).tail = [] := by
          rw [List.tail_drop]; exact List.drop_eq_nil_of_le (by omega)
        have hj' : j + 1 - (j / K + 1) = j - j / K := by omega
        simp only [shrinkBody, run_seq, run_tail, run_ifBlank, run_copy, Function.update_self,
          gWc, hb, ↓reduceIte, Function.update_of_ne h7.symm, gv Wp (Ne.symm h4) (Ne.symm h7)
            (Ne.symm h9)]
        funext t
        simp only [G, Function.update_apply, e1, e2, hj', List.drop_zero]
        split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all)
      · have hb : ((s Wp).drop (j % K)).tail = (s Wp).drop (j % K + 1) := List.tail_drop ..
        have hne : (s Wp).drop (j % K + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have hj' : j + 1 - j / K = j - j / K + 1 := by have := Nat.div_le_self j K; omega
        simp only [shrinkBody, run_seq, run_tail, run_ifBlank, Function.update_self, gWc, hb,
          hne, ↓reduceIte, Function.update_of_ne h5, gT]
        funext t
        simp only [G, Function.update_apply, e1, e2, hj', List.tail_drop]
        split_ifs <;> first | rfl | (subst_vars; first | contradiction | simp_all))
  simp only [shrink, run_seqs_cons, run_seqs_nil] at hs0 ⊢
  rw [hs0, hloop, hX']
  simp only [G, Nat.mul_mod_left, List.drop_zero, Nat.mul_div_cancel _ hK]

theorem noGrow_shrink : (shrink Cu Wc T X Wp).NoGrow := rfl

theorem cnt_shrink (M : ℕ) (s : Store k) (h8 : T ≠ X) (h6 : Wc ≠ X) (h0 : 0 < (s X).length) :
    cnt M (shrink Cu Wc T X Wp) s =
      2 * (2 * M + 3) + (2 * M + 4 + (s X).length * (2 * M + 4 + (2 * (2 * M + 3) + 1))) := by
  have hb : ∀ t : Store k, cnt M (shrinkBody Wc T Wp) t = 2 * (2 * M + 3) + 1 := fun t => by
    simp only [shrinkBody, cnt, Prim.pad, ite_self]; ring
  simp only [shrink, seqs, cnt, Prim.pad]
  rw [cnt_cloop_const M Cu X _ _ hb _ (by simpa [Function.update_apply, h8.symm, h6.symm] using h0)]
  simp [Function.update_apply, h8.symm, h6.symm]
  ring

end Shrink

end SigabaNeo.ComponentMachines.RingArithmetic

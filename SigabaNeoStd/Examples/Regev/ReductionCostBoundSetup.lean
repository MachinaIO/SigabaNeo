import SigabaNeoStd.Examples.Regev.ReductionCostBoundHandle

/-!
# The cost of the reduction: the setup

The setup of the reduction costs a polynomial in a bound `M` on its constants and on the number
of the adversary's input buffers (`Red.work_setup`). The shapes of the adversary's input regions
enter only `FillChunks` and `LenRegion`, whose output ports have width `0`: they cost nothing for
them.
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Examples.Regev.Red

open SigabaNeo.Graph SigabaNeo.Program

section Setup

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (M : ℕ) (j : String)

theorem fillInputs_length (ins : List String) (shapes : List (ℕ × ℕ)) (inpLen : ℕ) :
    (fillInputs C A ins shapes inpLen).length ≤ ins.length + 1 := by
  unfold fillInputs
  split
  · simp
  · rename_i b n0 w0 rest h
    have := congrArg List.length h
    simp only [List.length_zip, List.length_cons] at this
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
    omega

theorem work_setup (hM : Bnd C M) (κ : ℕ) (env : String → ℕ) (ins : List String)
    (shapes : List (ℕ × ℕ)) (hins : ins.length ≤ M) :
    exactWork (rgraph C A kA a) κ (setup C A j ins shapes) env ≤
      (2 * M + 14) * (2 * (M + 1) * (Cs * (16 * (M + 1) ^ 8))) := by
  obtain ⟨hκ, hL, hQ, hW, hV, hm, hn, hK, hmn, hPK, hCT, hLans, hNx, hZ, h1⟩ := hM
  have hU := U_ge M
  have hU1 : Cs * (16 * (M + 1) ^ 8) ≤ 2 * (M + 1) * (Cs * (16 * (M + 1) ^ 8)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hb : C.bit.toNat ≤ 1 := by cases C.bit <;> simp
  refine le_trans (seq_le _ _ _ _ _ fun n hn => ?_) (Nat.mul_le_mul_right _ ?_)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hn
    any_goals (refine le_trans ?_ hU1; wk)
    · refine le_trans (loop_le _ _ _ _ _ _ (2 * (Cs * (16 * (M + 1) ^ 8))) fun k hk => ?_) ?_
      · have := wk_const (rgraph C A kA a) κ (bindVar env j k) [] [frj "r.in" j 1] M (cs 1) (cs 1)
          (by simp [Size.eval]; omega) (by simp [Size.eval]; omega)
        rw [roundGlue_eval]
        simp [Node.refs, Node.refsAll, termE, frj, Index.linearIn, Index.coef, Size.mentions,
          Size.vars, Size.eval] at this ⊢
        omega
      · simp only [Size.eval]
        exact le_trans (Nat.mul_le_mul_right _ hκ) (by rw [Nat.mul_comm 2]; nlinarith)
    · simp [exactWork, leafGlue, fr, Size.eval]
      omega
    · unfold fillInputs at hn
      split at hn
      · simp at hn
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hn
        rcases hn with (rfl | rfl) | ⟨t, _, rfl⟩
        · exact le_trans (by wk) hU1
        · exact le_trans (wk_fc _ _ _ _ _ _ _ _ _ M (by simp [Size.eval]; omega)
            (by simp [Size.eval]; omega)) hU1
        · exact le_trans (wk_lr _ _ _ _ _ _ _ _ M (by simp [Size.eval]; omega)) hU1
  · have := fillInputs_length C A ins shapes C.κ
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end Setup

end SigabaNeo.Examples.Regev.Red

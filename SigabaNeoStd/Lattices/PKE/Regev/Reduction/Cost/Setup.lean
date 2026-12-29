import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Cost.Handle

/-!
# The cost of the reduction: the setup

The setup cost is polynomial in `M`, which bounds the reduction's constants,
the number of input buffers and the bits in each input buffer.
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost

open SigabaNeo.Circuit SigabaNeo.Program

section Setup

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (M : ℕ) (j : String)

theorem fillInputs_length (ins : List String) :
    (fillInputs C A ins).length ≤ ins.length + 1 := by
  cases ins <;> simp [fillInputs]

theorem work_setup (hM : Bnd C M) (κ : ℕ) (env : String → ℕ) (ins : List String)
    (hins : ins.length ≤ M)
    (hbits : ∀ b ∈ ins, (lexp A b).eval κ env * (wexp A b).eval κ env ≤ M) :
    exactWork (rcircuit C A kA a) κ (setup C A j ins) env ≤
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
      · have := (wk_const hc_Const) (rcircuit C A kA a) κ (bindVar env j k) [] [frj "r.in" j 1] M (cs 1) (cs 1)
          (by simp [Size.eval]; omega) (by simp [Size.eval]; omega)
        rw [roundGlue_eval]
        simp [Node.refs, Node.refsAll, termE, frj, Index.linearIn, Index.coef, Size.mentions,
          Size.vars, Size.eval] at this ⊢
        omega
      · simp only [Size.eval]
        exact le_trans (Nat.mul_le_mul_right _ hκ) (by rw [Nat.mul_comm 2]; nlinarith)
    · simp [exactWork, leafGlue, fr, Size.eval]
      omega
    · cases ins with
      | nil => simp [fillInputs] at hn
      | cons b rest =>
        simp only [fillInputs, List.mem_cons, List.mem_map] at hn
        rcases hn with rfl | ⟨b', hb', rfl⟩
        · exact le_trans ((wk_pw hc_PW) _ _ _ _ _ _ _ _ _ M (hbits b List.mem_cons_self)
            (by simp [Size.eval]; omega) (by simp [Size.eval]; omega)) hU1
        · exact le_trans ((wk_lr hc_LR) _ _ _ _ _ _ _ _ M (hbits b' (List.mem_cons_of_mem _ hb'))
            (by simp [Size.eval]; omega)) hU1
  · have := fillInputs_length C A ins
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end Setup

end SigabaNeo.Lattices.PKE.Regev.Red

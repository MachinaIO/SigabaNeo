import PE.ExpLUT.RunHeadSafe

/-!
# Safety of `shortRows`

Output shapes of the short Components, the loop variables `ci`, `cj`, `zi`, the index bounds of the
short rows, and `sf_safe_short S κ`: `sf_safe` extended to the nodes of `shortRows`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo SigabaNeo.Circuit

/-! ### Safety of the short rows -/

theorem outShape_Short (op : Short.Op) (K : ℕ) : OutShape (Short.component op) [K] :=
  outShape_one _ _ _ rfl _ (fun _ _ => rfl)
    (fun _ _ => by simp [Short.component, Component.env, pt, Size.eval, List.lookup_cons])
    (fun _ _ y hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      simpa [Short.component, Component.env, pt, Size.eval, List.lookup_cons, SigabaNeo.Circuit.Ops.par] using
        Short.value_lt op K _ _)
theorem outShape_ShortMul (K : ℕ) : OutShape ShortMul [K] := outShape_Short .times K
theorem outShape_WordAdd (K : ℕ) : OutShape WordAdd [K] := outShape_Short .plus K
theorem outShape_WordSub (K : ℕ) : OutShape WordSub [K] := outShape_Short .minus K

theorem noBufVar_ci (S : ℕ) : NoBufVar (explutCircuit S) "ci" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_cj (S : ℕ) : NoBufVar (explutCircuit S) "cj" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide
theorem noBufVar_zi (S : ℕ) : NoBufVar (explutCircuit S) "zi" := by
  unfold NoBufVar; rw [buffers_explutCircuit]; decide

/-- The `2N` buckets and the product slot fit in `Ak`. -/
theorem short_two_bound (S κ : ℕ) :
    2 * envG S κ "N" + 1 ≤ envG S κ "M4" * envG S κ "N" := by
  rw [env_M4, envD_K, envD_N]
  have hK := (Dim.dims S κ).hK
  have hN := (Dim.dims S κ).N_pos
  nlinarith

theorem short_ar_bound (S κ : ℕ) :
    envG S κ "M4" * envG S κ "N" ≤ envG S κ "W" * envG S κ "M4" * envG S κ "N" := by
  have hW : 1 ≤ envG S κ "W" := by rw [env_W]; exact Nat.one_le_two_pow
  rw [Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ hW

theorem word_bound {a b c N : ℕ} (hc : c < b) (ha : a < N) : N * c + a + 1 ≤ b * N := by
  have : (c + 1) * N ≤ b * N := Nat.mul_le_mul_right _ hc
  nlinarith

theorem tensor_word_bound {o cols len r c cj N : ℕ} (hcj : cj < N)
    (h : o * N + (cols * N * r + N * c) + N ≤ len * N) :
    o * N + (cols * N * r + (N * c + cj)) + 1 ≤ len * N := by omega

/-- `sf_safe` with the nodes of `shortRows`. -/
macro "sf_safe_short" S:term:max κ:term:max : tactic => `(tactic| (
  simp only [ctRows, dotRow, pkRows, pkCell, tensorRows, tensorRow, shortRows, ShortRow.row,
    ShortRow.clear, ShortRow.grid, ShortRow.cell, ShortRow.fold, ShortRow.loRef, ShortRow.hiRef,
    ShortRow.slotRef, ShortRow.bucketRef, ShortRow.digitRef, ShortRow.outRef, ShortRow.wordAt,
    List.cons_append, List.nil_append, outShape_ShortMul, outShape_WordAdd, outShape_WordSub,
    noBufVar_ci, noBufVar_cj, noBufVar_zi, SafeAll, Safe, List.map_cons, List.map_nil, Size.eval, outShape_RAdd, outShape_RSub, outShape_MatMulT, outShape_VecMat, outShape_Aut, outShape_GInvT, outShape_GDec, outShape_ScaleG, outShape_MonoMul, outShape_EncBit, outShape_LutCoefs, outShape_Decode, outShape_InBox, outShape_Mask, outShape_SampleBox, outShape_Pack, outShape_Unpack, outShape_Frame, outShape_Const, outShape_RotBlocks, outShape_Field, outShape_TableParse, true_and, and_true,
    safe_digitRows_Acur, safe_digitRows_Cm, safe_digitRows_Ak, safe_digitRows_Mid,
    safe_digitRows_Gc, safe_digitRows_aG, noBufVar_row, noBufVar_col, noBufVar_i, noBufVar_j, noBufVar_k, noBufVar_t]
  simp (config := {decide := true}) only [ShortMul, WordAdd, WordSub, Short.component, RAdd, RSub, MatMulT, VecMat, Aut, GInvT, GDec, ScaleG, MonoMul, EncBit, LutCoefs, Decode, InBox, Mask, SampleBox, Pack, Unpack, Frame, Const, RotBlocks, Field, TableParse,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, InOK, OutOK, MoveOK, OneOK, bufOK_some,
    bufsf_sin, bufsf_sout, bufsf_ein, bufsf_eout, bufsf_kin, bufsf_kout, bufsf_din, bufsf_dout, bufsf_xlen, bufsf_klen, bufsf_dlen, bufsf_klo, bufsf_flen, bufsf_fok, bufsf_tok, bufsf_vok, bufsf_bok, bufsf_zbit, bufsf_mu, bufsf_wM, bufsf_wS, bufsf_wC, bufsf_wT, bufsf_wX, bufsf_wU, bufsf_xb, bufsf_tab, bufsf_mode, bufsf_mpk, bufsf_tr, bufsf_ct, bufsf_key, bufsf_one, bufsf_r1, bufsf_acc, bufsf_e10, bufsf_e01, bufsf_sv, bufsf_sw, bufsf_g0, bufsf_g1, bufsf_x1, bufsf_x2, bufsf_x3, bufsf_g2, bufsf_ck, bufsf_ccur, bufsf_Acur, bufsf_Ak, bufsf_Mid, bufsf_Gc, bufsf_Cm, bufsf_aG, bufsf_tA, bufsf_zero, bufsf_VA, bufsf_VM, bufsf_VC, bufsf_VG, bufsf_big, bufsf_big2, bufsf_Ar, bufsf_cr, bufsf_coef, bufsf_yk, bufsf_gk, bufsf_tg, bufsf_zk, bufsf_sB, bufsf_sT, Component.env, lookup_cons_ite, pt, Index.eval, List.sum_nil, List.sum_cons, Size.eval,
    List.map_nil, List.map_cons, zero_add, add_zero, ite_true, ite_false, getD_some_sf,
    List.lookup_nil, le_refl, true_and, and_true, implies_true, Nat.mul_one, Nat.one_mul, bindVar]
  repeat' (first | apply And.intro | intro _ _)
  all_goals first
    | (with_reducible exact tensor_scratch_bound _ _)
    | (have := short_two_bound $S $κ; omega)
    | ((with_reducible apply word_bound) <;> assumption)
    | (rename_i r hr zi hzi; have := word_bound hr hzi; have := short_ar_bound $S $κ; omega)
    | (rename_i r hr c hc ci hci cj hcj
       (with_reducible refine tensor_word_bound hcj (tensor_cell_bound hc hr ?_))
       clear hc hr hci hcj c r ci cj
       sf_arith)
    | (rename_i r hr j hj c hc
       first
         | (with_reducible refine tensor_cell_bound hc hr ?_)
         | (with_reducible refine tensor_cell_bound hj hr ?_)
         | (with_reducible refine pk_plain_bound hc hj ?_)
         | (with_reducible refine pk_plain_bound hj hr ?_)
       clear hc hj hr c j r
       sf_arith)
    | (rename_i r hr c hc; (with_reducible refine pk_plain_bound hc hr ?_); clear hc hr c r; sf_arith)
    | (rename_i r hr c hc; (with_reducible refine tensor_cell_bound hc hr ?_); clear hc hr c r; sf_arith)
    | (rename_i r hr c hc; with_reducible exact ct_row_bound hr)
    | (rename_i r hr c hc; (with_reducible refine ct_cell_bound hc hr ?_); clear hc hr c r; sf_arith)
    | sf_arith))

end AdvancedCryptography.ExpLUT.Arch

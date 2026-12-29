import PE.ExpLUT.ReductionOracleKeyChBody
import PE.ExpLUT.RunStepEnv

/-!
# The key channel: the middle of `key` cannot fail

`safe_keyMid`: the conditions `Arch.Safe` hold for every node of `keyMid C` on the virtual circuit
`oimp C`, in every environment (the sizes are constants, the loop variables are bound by the
loops). The size inequalities are proved by `kc_arith`, the analogue of `Arch.sf_arith` with the
equations `oenv_*` of the named sizes.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit Arch

theorem bpStates_lt (S b : ℕ) (tab xb : List ℕ) : ∀ i, bpStates S b tab xb i < 2 ^ b
  | 0 => Nat.two_pow_pos _
  | _ + 1 => Nat.mod_lt _ (Nat.two_pow_pos _)

theorem outShape_BPRun (S b T k : ℕ) : OutShape BPRun [S, b, T, k] := by
  intro xs cs
  refine ⟨rfl, ?_⟩
  simp only [BPRun, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨by simp [Component.env, Arch.pt, Size.eval, par, List.lookup_cons], ?_⟩,
    ⟨by simp [Component.env, Arch.pt, Size.eval, par, List.lookup_cons], ?_⟩,
    ⟨rfl, ?_⟩⟩
  · intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨i, -, rfl⟩ := hy
    simpa [Component.env, Arch.pt, Size.eval, par, List.lookup_cons] using bpStates_lt _ _ _ _ i
  · intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨i, -, rfl⟩ := hy
    simpa [Component.env, Arch.pt, Size.eval, par, List.lookup_cons] using Nat.mod_lt _ (Nat.two_pow_pos _)
  · simpa [Component.env, Arch.pt, Size.eval] using Bool.toNat_lt _

/-- The equations of the named sizes of the own code, down to `b`, `N`, `K`, `mb`, `kk`. -/
macro "kc_env" : tactic => `(tactic| simp only [oenv_C2, oenv_M4, oenv_G4, oenv_AD, oenv_CD,
  oenv_J2, oenv_BC, oenv_oH, oenv_oa, oenv_oA0, oenv_oAin, oenv_oAaut, oenv_od, oenv_P, oenv_ch,
  oenv_cca, oenv_ccb, oenv_cci, oenv_cc0, oenv_ccm, oenv_Cc, oenv_kE, oenv_kL, oenv_KC, oenv_RB,
  oenv_Lmpk, oenv_Lct, oenv_Lsk, oenv_Lans, oenv_oR0, oenv_oIn, oenv_oAu, oenv_nP, oenv_nL,
  oenv_nLp, oenv_nR, oenv_nV, oenv_W, oenv_kk] at *)

theorem oenv_M4' (C : Consts) : C.oenv "M4" = 2 * C.oenv "C2" := by
  rw [oenv_M4, oenv_C2]; ring
theorem oenv_G4' (C : Consts) : C.oenv "G4" = C.oenv "C2" * C.oenv "C2" := by
  rw [oenv_G4, oenv_C2]; ring
theorem oenv_AD' (C : Consts) : C.oenv "AD" = 2 * (C.oenv "C2" * C.oenv "C2" * C.oenv "C2") := by
  rw [oenv_AD, oenv_C2]; ring
theorem oenv_CD' (C : Consts) : C.oenv "CD" = C.oenv "C2" * C.oenv "C2" * C.oenv "C2" := by
  rw [oenv_CD, oenv_C2]; ring

/-- The equations of the named sizes in terms of `C2` instead of `K` (for loops over `c < C2`). -/
macro "kc_env2" : tactic => `(tactic| simp only [oenv_M4', oenv_G4', oenv_AD', oenv_CD',
  oenv_J2, oenv_BC, oenv_oH, oenv_oa, oenv_oA0, oenv_oAin, oenv_oAaut, oenv_od, oenv_P, oenv_ch,
  oenv_cca, oenv_ccb, oenv_cci, oenv_cc0, oenv_ccm, oenv_Cc, oenv_kE, oenv_kL, oenv_KC, oenv_RB,
  oenv_Lmpk, oenv_Lct, oenv_Lsk, oenv_Lans, oenv_oR0, oenv_oIn, oenv_oAu, oenv_nP, oenv_nL,
  oenv_nLp, oenv_nR, oenv_nV, oenv_W, oenv_kk] at *)

theorem idxA (C2 N c d : ℕ) (hc : c < C2) (hd : d < C2) :
    C2 * N * d + N * c + N ≤ C2 * C2 * N := by
  have h : C2 * d + c + 1 ≤ C2 * C2 := by nlinarith
  calc C2 * N * d + N * c + N = (C2 * d + c + 1) * N := by ring
    _ ≤ C2 * C2 * N := Nat.mul_le_mul_right _ h

theorem idxB (b mb C2 N t j c d : ℕ) (ht : t < b) (hj : j < 2 ^ t) (hc : c < C2) (hd : d < C2) :
    ((2 ^ t + j) * ((2 ^ b * mb + 2 ^ b * (2 * b) * C2) * C2) + (2 ^ b * mb + 2 * t * C2) * C2) * N +
        (C2 * N * c + N * d) + N ≤
      2 ^ b * ((2 ^ b * mb + 2 ^ b * (2 * b) * C2) * C2) * N := by
  have hW : 2 ^ t + j + 1 ≤ 2 ^ b := pow_hint ht hj
  have hW1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  set W := 2 ^ b
  set R := (W * mb + W * (2 * b) * C2) * C2
  have g1 : 2 * t * C2 + c + 1 ≤ W * (2 * b) * C2 := by
    have : 2 * t * C2 + c + 1 ≤ 2 * b * C2 := by nlinarith
    calc 2 * t * C2 + c + 1 ≤ 2 * b * C2 := this
      _ = 1 * (2 * b * C2) := by ring
      _ ≤ W * (2 * b * C2) := Nat.mul_le_mul_right _ hW1
      _ = W * (2 * b) * C2 := by ring
  have f1 : (d + 1) * N ≤ C2 * N := Nat.mul_le_mul_right _ hd
  have f2 : (W * mb + 2 * t * C2 + c + 1) * C2 * N ≤ R * N :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have f3 : (2 ^ t + j + 1) * R * N ≤ W * R * N :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hW)
  nlinarith

/-- An inequality between sizes of the own code, inside loops. -/
macro "kc_arith" : tactic =>
  `(tactic| first
    | ((try kc_env) <;> (sf_pow; sf_subst; (try ring_nf at *) <;> omega))
    | ((try kc_env2) <;> (sf_pow; sf_subst; (try ring_nf at *) <;> omega))
    | ((try kc_env2) <;> first
      | with_reducible exact idxA _ _ _ _ ‹_› ‹_›
      | with_reducible exact idxB _ _ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›))

/-- Unfold `Safe` for nodes of the own code on `oimp C` and prove the size inequalities. -/
macro "kc_safe" : tactic => `(tactic| (
  simp only [SafeAll, Safe, List.map_cons, List.map_nil, Size.eval, outShape_RAdd, outShape_RSub,
    outShape_MatMulT, outShape_VecMat, outShape_Aut, outShape_GInvT, outShape_GDec, outShape_ScaleG,
    outShape_MonoMul, outShape_EncBit, outShape_LutCoefs, outShape_Decode, outShape_InBox,
    outShape_Mask, outShape_SampleBox, outShape_Pack, outShape_Unpack, outShape_Frame,
    outShape_Const, outShape_RotBlocks, outShape_Field, outShape_TableParse, outShape_BPRun,
    true_and, and_true,
    noBufVar_oimp]
  simp (config := {decide := true}) only [Arch.RAdd, Arch.RSub, Arch.MatMulT, Arch.VecMat,
    Arch.Aut, Arch.GInvT, Arch.GDec, Arch.ScaleG, Arch.MonoMul, Arch.EncBit, Arch.LutCoefs,
    Arch.Decode, Arch.InBox, Arch.Mask, Arch.SampleBox, Arch.Pack, Arch.Unpack, Arch.Frame,
    Arch.Const, Arch.RotBlocks, Arch.Field, Arch.TableParse, BPRun,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, InOK, OutOK, MoveOK, OneOK, bufOK_some,
    ob_Acur, ob_Ak, ob_Ar, ob_Cm, ob_Gc, ob_Gt, ob_Kn, ob_Mid, ob_R, ob_Rp, ob_Rr, ob_Tx, ob_VA, ob_VC, ob_VG, ob_VM, ob_VY, ob_Vr, ob_Zm, ob_aG, ob_al, ob_ans, ob_bok, ob_ck, ob_coef, ob_ct, ob_dz, ob_e01, ob_e10, ob_g0, ob_g2, ob_gk, ob_key, ob_key2, ob_mj, ob_mode, ob_mpk, ob_mu, ob_mu2, ob_one, ob_out, ob_q, ob_ql, ob_r1, ob_sB, ob_sel, ob_sv, ob_tA, ob_tR, ob_tT, ob_tab, ob_tg, ob_tg2, ob_tok, ob_up, ob_ust, ob_uu, ob_vok, ob_xb, ob_yk, ob_yk2, ob_zbit, ob_zero, ob_zk, ob_zst, ob_zw,
    Component.env, Arch.lookup_cons_ite, Arch.pt, Index.eval, List.sum_nil, List.sum_cons, Size.eval,
    List.map_nil, List.map_cons, zero_add, add_zero, ite_true, ite_false, Arch.getD_some_sf,
    List.lookup_nil, le_refl, true_and, and_true, implies_true, Nat.mul_one, Nat.one_mul, bindVar]
  repeat' (first | apply And.intro | intro _ _)
  all_goals kc_arith))

variable (C : Consts)

set_option maxHeartbeats 4000000 in
/-- **The middle of `key` is safe.** -/
theorem safe_keyMid (kA : ℕ) (env : String → ℕ) : SafeAll (oimp C) kA (keyMid C) env := by
  simp only [keyMid]; kc_safe

/-- **The head of `key` is safe.** -/
theorem safe_keyHead (kA : ℕ) (env : String → ℕ) : SafeAll (oimp C) kA (keyHead C) env := by
  simp only [keyHead]; kc_safe

/-- **The end of `key` is safe.** -/
theorem safe_keyEnd (kA : ℕ) (env : String → ℕ) : SafeAll (oimp C) kA keyEnd env := by
  simp only [keyEnd]; kc_safe

end AdvancedCryptography.ExpLUT.Red.Oracle

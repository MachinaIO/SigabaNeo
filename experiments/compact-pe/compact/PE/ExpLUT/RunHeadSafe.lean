import PE.ExpLUT.RunHeadSteps

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo SigabaNeo.Circuit

macro "read_safe" : tactic => `(tactic| (
  simp only [SafeAll, Safe, List.map_cons, List.map_nil, Size.eval, ShortRead.shape, outShape_Pack,
    outShape_Frame, outShape_Const, outShape_Field, outShape_TableParse, true_and, and_true]
  simp (config := {decide := true}) only [ReadFrame, FrameRead.component, Pack, Frame, Const, Field, TableParse,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, InOK, OutOK, MoveOK, OneOK, bufOK_some,
    bufsf_kin, bufsf_din, bufsf_flen, bufsf_fok, bufsf_tok, bufsf_vok, bufsf_wM, bufsf_wS,
    bufsf_wC, bufsf_wT, bufsf_tab, bufsf_mode, bufsf_mpk, bufsf_tr, bufsf_key,
    Component.env, lookup_cons_ite, pt, Index.eval, List.sum_nil, List.sum_cons, Size.eval,
    List.map_nil, List.map_cons, zero_add, add_zero, ite_true, ite_false, getD_some_sf,
    List.lookup_nil, le_refl, true_and, and_true, implies_true, Nat.mul_one, Nat.one_mul, bindVar]
  simp only [env_Kin, env_Din, env_Lmsk, env_Lsk, env_LT, env_Lkey, env_Lmpk, env_RB,
    env_Tn, env_W] at *
  repeat' apply And.intro
  all_goals first | (exact fun _ h => False.elim h) | omega | (ring_nf at *; omega)))

theorem safe_keyHead (S κ : ℕ) : SafeAll (explutCircuit S) κ keyHead (envG S κ) := by
  have hpad := ShortRead.pad_le S κ
  simp only [keyHead]
  read_safe

theorem safe_decHead (S κ : ℕ) : SafeAll (explutCircuit S) κ decHead (envG S κ) := by
  have hpad := ShortRead.pad_le S κ
  simp only [decHead]
  read_safe

end AdvancedCryptography.ExpLUT.Arch
